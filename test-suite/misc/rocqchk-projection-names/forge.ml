(* Rewrite Attack.vo in place so that the projection f of boom's body gets the
   inductive whose user name is R2 and whose canonical name is R's, and boom's
   type becomes False: boom is then a closed proof of False if the field type
   is looked up by user name (the field of R2 is False). Run from test-suite
   as ocaml forge.ml Attack.vo. *)

#use "./misc/vo_rewrite.ml";;

let block tag fields =
  let b = Obj.new_block tag (Array.length fields) in
  Array.iteri (Obj.set_field b) fields;
  b

let expect what tag size o =
  if Obj.is_int o || Obj.tag o <> tag || Obj.size o <> size then
    failwith ("unexpected " ^ what)

(* An inductive name is Same [| kn |] (tag 0) or Dual [| user; canonical |]
   (tag 1); a kn is [| modpath; label; hash |]. *)
let user name = field name 0
let canonical name = field name (Obj.size name - 1)
let label kn : string = Obj.obj (field kn 1)

(* Ind [| ((name, index), instance) |] (tag 11) *)
let ind_name n = expect "Ind" 11 1 n; field (field (field n 0) 0) 0

let forge data =
  let disk = Obj.repr (Marshal.from_string data 0) in
  let root = structure_of_module (field (field disk 0) 1) in
  (* SFBconst [| constant_body |]; field 2 of a constant_body is its body,
     Def [| term |] (tag 1), and field 3 its type. *)
  let constant name =
    let b = find_field name root in
    expect name 0 1 b;
    field b 0
  in
  (* f2 : forall _ : R2, False, Prod [| binder; Ind R2; Ind False |] (tag 6) *)
  let f2_type = field (constant "f2") 3 in
  expect "type of f2" 6 3 f2_type;
  let r2 = ind_name (field f2_type 1) and false_ind = field f2_type 2 in
  if label (user r2) <> "R2" || label (user (ind_name false_ind)) <> "False" then
    failwith "unexpected type of f2";
  (* boom := Proj [| projection; relevance; Build_R I |] (tag 16), a projection
     [| repr; unfolded |] and its repr [| (name, index); npars; arg |] *)
  let boom = constant "boom" in
  let proj = field (field boom 2) 0 in
  expect "projection in boom" 16 3 proj;
  let p = field proj 0 in
  let repr = field p 0 in
  let ind = field repr 0 in
  let r = field ind 0 in
  if Obj.tag r <> 0 || label (user r) <> "R"
     || label (user (ind_name (field boom 3))) <> "True" then
    failwith "unexpected boom";
  (* New blocks up to proj: f's body shares p, and R and Build_R share ind *)
  let ind' = block 0 [| block 1 [| user r2; canonical r |]; field ind 1 |] in
  let repr' = block 0 [| ind'; field repr 1; field repr 2 |] in
  Obj.set_field proj 0 (block 0 [| repr'; field p 1 |]);
  Obj.set_field boom 3 false_ind;
  Marshal.to_string (Obj.obj disk) []

let () =
  match Sys.argv with
  | [| _; file |] -> rewrite_library file forge
  | _ -> failwith "usage: ocaml forge.ml Attack.vo"
