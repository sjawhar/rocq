(* Forge the .vo file of misc/rocqchk_mexpr_apply.sh. The code is
   deliberately independent of Rocq's OCaml libraries: this is an untrusted
   file producer, not another path through the kernel API.

   ocaml forge.ml LIB.vo OUT.vo
     Rewrite the module R := F A of LIB.vo, defined by a functor application,
     so that its argument is the module Nowhere, a sibling path that no
     library holds.

   The values read and written are laid out as in checker/values.ml:
   - library segment: (compiled_library, _, _); compiled_library field 1 is
     the root module_body;
   - module_body: field 0, the implementation wrapped in one constructor;
     field 1, the signature; signature: NoFunctor (tag 0) [structure];
     structure: a list of (label, field), a field being SFBmodule (tag 3)
     [module_body] among others;
   - implementation: Abstract (0) | FullStruct (1) | Algebraic (tag 0)
     [module_expr] | Struct (tag 1) [...]; module_expr: MENoFunctor (tag 0)
     [module_alg_expr] | MEMoreFunctor (tag 1) [module_expr];
     module_alg_expr: MEident (tag 0) [module path] | MEapply (tag 1)
     [module_alg_expr; module path] | MEwith (tag 2) [...];
   - module path: MPfile (tag 0) [dirpath] | MPbound (tag 1) [...] | MPdot
     (tag 2) [module path; label]. *)

type segment = {
  name : string;
  pos : int64;
  len : int64;
  hash : string;
}

let input_int64 ch =
  let rec go i accu =
    if i = 0 then accu
    else
      go (i - 1)
        (Int64.logor (Int64.shift_left accu 8)
           (Int64.of_int (input_byte ch)))
  in
  go 8 0L

let output_int64 ch n =
  for shift = 7 downto 0 do
    output_byte ch
      (Int64.to_int (Int64.logand 255L (Int64.shift_right_logical n (8 * shift))))
  done

let read_segments ch =
  seek_in ch 8;
  let summary_pos = input_int64 ch in
  LargeFile.seek_in ch summary_pos;
  let n = input_binary_int ch in
  Array.init n (fun _ ->
      let name = really_input_string ch (input_binary_int ch) in
      let pos = input_int64 ch in
      let len = input_int64 ch in
      let hash = really_input_string ch 16 in
      { name; pos; len; hash })

let read_vo file =
  let input = open_in_bin file in
  let header = really_input_string input 8 in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        segment, really_input_string input (Int64.to_int segment.len))
      (read_segments input)
  in
  close_in input;
  header, contents

(* Write [dst] with the segments of [src], each one named in [edits] replaced
   by its edit of the segment's data. [dst] may be [src]. *)
let rewrite src dst edits =
  let header, contents = read_vo src in
  let temporary = dst ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (segment, data) ->
        let data =
          match List.assoc_opt segment.name edits with
          | None -> data
          | Some edit -> edit data
        in
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name = segment.name; pos; len = Int64.of_int (String.length data); hash })
      contents
  in
  let summary_pos = LargeFile.pos_out output in
  output_binary_int output (Array.length rewritten);
  Array.iter
    (fun segment ->
      output_binary_int output (String.length segment.name);
      output_string output segment.name;
      output_int64 output segment.pos;
      output_int64 output segment.len;
      output_string output segment.hash)
    rewritten;
  LargeFile.seek_out output 8L;
  output_int64 output summary_pos;
  close_out output;
  Sys.rename temporary dst

let field v i = Obj.field v i

let string o : string = Obj.obj o

(* [o] with its field [i] replaced by [f] of it. A value can be shared with
   another part of the file, so [o] is copied, not modified. *)
let upd i f o =
  let x = field o i in
  let y = f x in
  if y == x then o
  else begin
    let o = Obj.dup o in
    Obj.set_field o i y;
    o
  end

(* The structure [structure] with [f] applied to the module_body of its
   field labelled [name]. *)
let rec on name f structure =
  if Obj.is_int structure then failwith ("missing structure field " ^ name)
  else if String.equal (string (field (field structure 0) 0)) name then
    upd 0 (upd 1 (upd 0 f)) structure
  else upd 1 (on name f) structure

let check tag what o =
  if Obj.is_int o || Obj.tag o <> tag then failwith ("unexpected " ^ what);
  o

(* The module_body of R := F A with the argument of the functor application
   replaced by the sibling module path Nowhere, which no library holds. *)
let rewrite_apply mb =
  let set_label mp = upd 1 (fun _ -> Obj.repr "Nowhere") (check 2 "argument module path (MPdot)" mp) in
  let set_apply mae = upd 1 set_label (check 1 "functor application (MEapply)" mae) in
  let set_mexpr me = upd 0 set_apply (check 0 "module expression (MENoFunctor)" me) in
  let set_impl impl = upd 0 set_mexpr (check 0 "implementation (Algebraic)" impl) in
  upd 0 (upd 0 set_impl) mb

let on_struc f = upd 1 (upd 0 f)

let marshalled f data = Marshal.to_string (f (Marshal.from_string data 0)) []

let () =
  match Array.to_list Sys.argv with
  | [ _; src; dst ] ->
    rewrite src dst [ "library", marshalled (upd 0 (upd 1 (on_struc (on "R" rewrite_apply)))) ]
  | _ ->
    prerr_endline "usage: ocaml forge.ml LIB.vo OUT.vo";
    exit 2
