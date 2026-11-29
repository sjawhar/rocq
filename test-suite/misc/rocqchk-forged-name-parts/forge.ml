(* Untrusted .vo producer for misc/rocqchk_forged_name_parts.sh: it gives
   another canonical name to the second of two leaves of a compiled term that
   share a user name. As misc/rocqchk-delta-alias/forge.ml, it uses only the
   OCaml standard library. The layouts are those of checker/values.ml:

   - library segment: (compiled_library, _, _), where field 1 of
     compiled_library is the library's module_body;
   - opaques segment: array of option ((constr * delayed_universes) * bool);
   - module_body: [| _; signature; _; _ |], where a signature is NoFunctor
     (tag 0) [| structure |] or MoreFunctor (tag 1);
   - structure: list of (label, field), where a field is a constant (tag 0)
     [| constant_body |] or a module (tag 3) [| module_body |];
   - constant_body: field 2 is the body, Def (tag 1) [| constr |] or
     OpaqueDef (tag 2) [| opaque |]; field 3 is the type;
   - opaque: [| substitution list; cooking list; dirpath; index |];
   - constr: App (tag 9) [| head; arguments |], Const (tag 10)
     [| (name, instance) |], Ind (tag 11) [| ((name, int), instance) |],
     Construct (tag 12) [| (((name, int), int), instance) |];
   - name: Same (tag 0) [| kn |] or Dual (tag 1) [| user kn; canonical kn |];
   - kn: [| modpath; label; hash |]. *)

let fail fmt = Printf.ksprintf failwith fmt

(* {1 Segments, adapted from misc/rocqchk-delta-alias/forge.ml's reader and writer} *)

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

(* The header of [file] and the name and data of each of its segments. *)
let read_vo file =
  let input = open_in_bin file in
  let header = really_input_string input 8 in
  let segments = read_segments input in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        segment.name, really_input_string input (Int64.to_int segment.len))
      segments
  in
  close_in input;
  header, contents

let write_vo file header contents =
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

(* The value of the segment [name], from the segments that [read_vo] read. *)
let segment_value contents name =
  match Array.find_opt (fun (n, _) -> String.equal n name) contents with
  | Some (_, data) -> (Marshal.from_string data 0 : Obj.t)
  | None -> fail "no %s segment" name

(* [contents] with the data of each segment that [edits] names replaced by
   its new value. *)
let replace contents edits =
  Array.map
    (fun (name, data) ->
      match List.assoc_opt name edits with
      | Some value -> name, Marshal.to_string value []
      | None -> name, data)
    contents

(* {1 Values} *)

let field = Obj.field
let tag = Obj.tag

let block t fields =
  let b = Obj.new_block t (Array.length fields) in
  Array.iteri (Obj.set_field b) fields;
  b

let expect what t size o =
  if Obj.is_int o || tag o <> t || Obj.size o <> size then
    fail "%s: expected a block of tag %d and size %d" what t size

(* [upd i f o] is a copy of [o] with field [i] replaced by its image by [f],
   or [o] when the image is the field. It never changes a block in place:
   unmarshalling keeps the sharing of the compiled term, where the two
   leaves of one name are one block. *)
let upd i f o =
  let x = field o i in
  let y = f x in
  if y == x then o
  else begin
    let o' = Obj.dup o in
    Obj.set_field o' i y;
    o'
  end

let set i v o = upd i (fun _ -> v) o

let map_array f a =
  let res = ref a in
  for i = 0 to Obj.size a - 1 do
    let x = field a i in
    let y = f x in
    if y != x then begin
      if !res == a then res := Obj.dup a;
      Obj.set_field !res i y
    end
  done;
  !res

let append a x = block 0 (Array.append (Array.init (Obj.size a) (field a)) [| x |])

let rec list_of o = if Obj.is_int o then [] else field o 0 :: list_of (field o 1)

let rec map_list f l =
  if Obj.is_int l then l
  else
    let hd = field l 0 and tl = field l 1 in
    let hd' = f hd and tl' = map_list f tl in
    if hd' == hd && tl' == tl then l else block 0 [| hd'; tl' |]

(* {1 Terms} *)

let user name = field name 0
let label kn : string = Obj.obj (field kn 1)

let const_tag = 10
let ind_tag = 11
let construct_tag = 12

(* The depth of the name in a Const, Ind or Construct leaf. *)
let name_depth = function
  | t when t = const_tag -> 2
  | t when t = ind_tag -> 3
  | t when t = construct_tag -> 4
  | t -> fail "constr tag %d is no leaf" t

let rec get depth o = if depth = 0 then o else get (depth - 1) (field o 0)
let rec put depth v o = if depth = 0 then v else upd 0 (put (depth - 1) v) o

let leaf_user leaf = user (get (name_depth (tag leaf)) leaf)

(* [map_leaves f c] replaces each Const, Ind and Construct leaf of [c] by its
   image by [f], an application's head before its arguments, as the kernel
   visits them. The terms of the test are applications of leaves; it enters
   nothing else, so [forge_second] fails on a term of another shape. *)
let rec map_leaves f c =
  match tag c with
  | 9 -> c |> upd 0 (map_leaves f) |> upd 1 (map_array (map_leaves f))
  | 10 | 11 | 12 -> f c
  | _ -> c

(* The user name of the first leaf of tag [kind] of [term] whose user name
   has the label [l]. *)
let find_user ~kind l term =
  let found = ref None in
  let visit leaf =
    if Option.is_none !found && tag leaf = kind && String.equal (label (leaf_user leaf)) l then
      found := Some (leaf_user leaf);
    leaf
  in
  ignore (map_leaves visit term);
  match !found with Some kn -> kn | None -> fail "no leaf with the label %s" l

(* [forge_second ~kind l ~can term] is [term] whose second leaf of tag
   [kind] whose user name has the label [l] gets the canonical name [can].
   [term] must hold exactly two such leaves, with one user name. *)
let forge_second ~kind l ~can term =
  let users = ref [] in
  let visit leaf =
    if tag leaf <> kind || not (String.equal (label (leaf_user leaf)) l) then leaf
    else begin
      let u = leaf_user leaf in
      users := u :: !users;
      if List.length !users = 2 then put (name_depth kind) (block 1 [| u; can |]) leaf
      else leaf
    end
  in
  let term' = map_leaves visit term in
  match !users with
  | [ u2; u1 ] when u1 = u2 ->
    Printf.printf "forged the second leaf with the label %s: canonical name %s\n" l (label can);
    term'
  | [ _; _ ] -> fail "the two leaves with the label %s have different user names" l
  | us -> fail "the term holds %d leaves with the label %s, not 2" (List.length us) l

(* {1 Libraries} *)

let structure what sign =
  expect (what ^ "'s signature") 0 1 sign;
  field sign 0

let find_field struc l =
  match List.find_opt (fun item -> String.equal (Obj.obj (field item 0)) l) (list_of struc) with
  | Some item -> field item 1
  | None -> fail "no field %s" l

let upd_field l f struc =
  let found = ref false in
  let struc =
    map_list
      (fun item ->
        if String.equal (Obj.obj (field item 0)) l then (found := true; upd 1 f item)
        else item)
      struc
  in
  if not !found then fail "no field %s" l;
  struc

let constant_body struc l =
  let sfb = find_field struc l in
  expect l 0 1 sfb;
  field sfb 0

let module_structure struc l =
  let sfb = find_field struc l in
  expect l 3 1 sfb;
  structure l (field (field sfb 0) 1)

let opaque struc l =
  let body = field (constant_body struc l) 2 in
  expect (l ^ "'s body (a proof)") 2 1 body;
  let o = field body 0 in
  expect (l ^ "'s opaque") 0 4 o;
  o

let definition struc l =
  let body = field (constant_body struc l) 2 in
  expect (l ^ "'s body (a definition)") 1 1 body;
  field body 0

let library_structure lib = structure "the library" (field (field (field lib 0) 1) 1)

(* The image of a module body [mb] by [f] on the structure of its signature. *)
let upd_signature what f mb =
  upd 1 (fun sign -> expect (what ^ "'s signature") 0 1 sign; upd 0 f sign) mb

(* The image of a library by [f] on its structure. *)
let upd_library_structure f lib = upd 0 (upd 1 (upd_signature "the library" f)) lib

(* The image of a structure by [f] on the structure of its module [l]. *)
let upd_module l f =
  upd_field l (fun sfb -> expect l 3 1 sfb; upd 0 (upd_signature l f) sfb)

(* The image of a structure by [f] on the opaque of its proof [l]. *)
let upd_opaque l f =
  upd_field l (fun sfb ->
      expect l 0 1 sfb;
      upd 0 (upd 2 (fun body -> expect (l ^ "'s body (a proof)") 2 1 body; upd 0 f body)) sfb)

(* The image of an entry of the opaques segment by [f] on its proof term. *)
let upd_proof f entry =
  expect "the proof's entry" 0 1 entry;
  upd 0 (upd 0 (upd 0 f)) entry

(* {1 The cases} *)

(* Leaves.v, as the new values of the segments they change. Cases const and
   ind: in the proof of target, the second Const leaf d or Ind leaf unit gets
   the canonical name of c or unit2. Case construct: in the proof of
   target_tt, the second Construct leaf tt, found by the label unit of its
   inductive, gets the canonical name of unit2. Cases subst-const and
   subst-ind: as const and ind, in the proof of M.target, which the library
   reads under the substitution of the functor application. That proof gets
   a new entry of the opaques segment: the entry it names is F.target's too,
   which the library reads with no substitution and which stays honest. *)
let forge_leaves case contents =
  let lib = segment_value contents "library" in
  let struc = library_structure lib in
  let others = definition struc "others" in
  let kind, l, can =
    match case with
    | "const" | "subst-const" -> const_tag, "d", find_user ~kind:const_tag "c" others
    | "ind" | "subst-ind" -> ind_tag, "unit", find_user ~kind:ind_tag "unit2" others
    | "construct" -> construct_tag, "unit", find_user ~kind:ind_tag "unit2" others
    | _ -> fail "no case %s" case
  in
  let forge = upd_proof (forge_second ~kind l ~can) in
  let opaques = segment_value contents "opaques" in
  let index_of o =
    let i : int = Obj.obj (field o 3) in
    if i < 0 || i >= Obj.size opaques then fail "proof index %d out of the opaques segment" i;
    i
  in
  match case with
  | "subst-const" | "subst-ind" ->
    let o = opaque (module_structure struc "M") "target" in
    if not (List.exists (fun s -> not (Obj.is_int s)) (list_of (field o 0))) then
      fail "M.target is not read under a substitution";
    let i = index_of o and fresh = Obj.size opaques in
    [ "library", upd_library_structure (upd_module "M" (upd_opaque "target" (set 3 (Obj.repr fresh)))) lib;
      "opaques", append opaques (forge (field opaques i)) ]
  | _ ->
    let i = index_of (opaque struc (if case = "construct" then "target_tt" else "target")) in
    [ "opaques", upd i forge opaques ]

(* ProofOfFalse.v: the axiom T becomes R, whose second leaf f in its type
   gets the canonical name of g. *)
let forge_false contents =
  [ "library",
    upd_library_structure (fun struc ->
        let r = constant_body struc "R" in
        let g = find_user ~kind:const_tag "g" (field (constant_body struc "T") 3) in
        let t = upd 3 (forge_second ~kind:const_tag "f" ~can:g) r in
        upd_field "T" (fun sfb -> expect "T" 0 1 sfb; set 0 t sfb) struc)
      (segment_value contents "library") ]

let () =
  match Sys.argv with
  | [| _; case; src; dst |] ->
    let header, contents = read_vo src in
    let edits = if case = "false" then forge_false contents else forge_leaves case contents in
    write_vo dst header (replace contents edits)
  | _ ->
    prerr_endline "usage: ocaml forge.ml (const|ind|construct|subst-const|subst-ind|false) SRC.vo DST.vo";
    exit 2
