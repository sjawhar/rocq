(* Rewrite the library segment of a .vo file so that the functor application
   that defines the module R applies F to the sibling module Nowhere, which no
   library holds. See checker/values.ml for the layout. *)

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

let field v i = Obj.field v i

let check tag what o =
  if Obj.is_int o || Obj.tag o <> tag then failwith ("unexpected " ^ what);
  o

let structure_of_module mb =
  let signature = field mb 1 in
  if Obj.is_int signature || Obj.tag signature <> 0 || Obj.size signature <> 1
  then failwith "unexpected functorized module";
  field signature 0

(* The module_body labelled [name] in [structure], a list of (label, field)
   pairs whose module fields are SFBmodule (tag 3). *)
let rec find_module name structure =
  if Obj.is_int structure then failwith ("missing structure field " ^ name)
  else
    let item = field structure 0 in
    let label = field item 0 in
    if not (Obj.is_int label) && Obj.tag label = Obj.string_tag
       && String.equal (Obj.obj label) name
    then begin
      let body = field item 1 in
      if Obj.is_int body || Obj.tag body <> 3 || Obj.size body <> 1 then
        failwith (name ^ " is not a module");
      field body 0
    end
    else find_module name (field structure 1)

(* The library segment [data] with the argument of R's functor application
   replaced by the sibling module path Nowhere. Module R := F A is an
   algebraic module with no module type (mod_type_alg = None), so its MEapply
   node has one owner and can be edited in place. *)
let forge_argument data =
  let disk = Obj.repr (Marshal.from_string data 0) in
  let root = structure_of_module (field (field disk 0) 1) in
  let rmod = find_module "R" root in
  let impl = check 0 "implementation (Algebraic)" (field (field rmod 0) 0) in
  let mexpr = check 0 "module expression (MENoFunctor)" (field impl 0) in
  let apply = check 1 "functor application (MEapply)" (field mexpr 0) in
  let arg = Obj.dup (check 2 "argument module path (MPdot)" (field apply 1)) in
  Obj.set_field arg 1 (Obj.repr "Nowhere");
  Obj.set_field apply 1 arg;
  Marshal.to_string (Obj.obj disk) []

let () =
  let file = Sys.argv.(1) in
  let input = open_in_bin file in
  let header = really_input_string input 8 in
  let segments = read_segments input in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        let data = really_input_string input (Int64.to_int segment.len) in
        let data =
          if String.equal segment.name "library" then forge_argument data
          else data
        in
        segment.name, data)
      segments
  in
  close_in input;
  let temporary = file ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (name, data) ->
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name; pos; len = Int64.of_int (String.length data); hash })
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
  Sys.rename temporary file
