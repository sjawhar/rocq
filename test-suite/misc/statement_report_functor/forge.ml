(* Give a library of misc/statement_report_functor.sh one of the shapes
   coqc never writes; an admitted library can hold each, since rocqchk does
   not check it. The file is rewritten in place.

     empty-body      Emp.vo, row E2: the body of the sealed functor FTh,
                     which declares Axiom a and Definition q := a in the
                     honest Emp.v, loses its field q. FTh's type, ST, still
                     declares q, and so does the type of FThZ := FTh Z, so
                     the statement e2 := FThZ.q still names a declaration
                     of the environment, and the body that FThZ applies
                     holds no field q.
     self-identity   Cyc.vo, row S10: R := Id Z becomes R := Id R.
     identity-cycle  Cyc.vo, row S11: Ping := Id Z becomes Ping := Id Pong,
                     where Pong := Id Ping.
     declared-alias-cycle
                     Cyc.vo, row S13: the alias E := X in the type of the
                     declared module D becomes E := D.E.

   The helpers, and the value layouts they rely on, module expressions
   included, are those of misc/rocqchk_forge_lib.ml; FTh's implementation
   is Struct, whose structure is the functor's body. Each block is checked
   to have the expected shape before it is used.

   Command:
     forge.ml SHAPE FILE.vo *)

#use "./misc/rocqchk_forge_lib.ml";;

(* [struc] without its field [name], which it must hold exactly once. Only
   the list cells in front of that field are copied. *)
let rec without struc name =
  if Obj.is_int struc then fail "no field %s" name
  else
    let item = field struc 0 and rest = field struc 1 in
    if String.equal (item_label item) name then begin
      if List.exists (fun it -> String.equal (item_label it) name) (list_of rest) then
        fail "two fields %s" name;
      rest
    end
    else block 0 [| item; without rest name |]

let empty_body root =
  let app = impl_of (module_of root "FThZ") in
  if not (is_block app) || tag app <> 0 then
    fail "FThZ's implementation is %s, not Algebraic" (impl_kind app);
  let impl = impl_of (module_of root "FTh") in
  expect ~size:2 "FTh's implementation (Struct)" 1 impl;
  ignore (constant_of (field impl 1) "q");
  (* The fields 0 of SFBmodule, of module_body and of the implementation
     wrapper, then the structure, field 1 of Struct. *)
  struc_update root "FTh" (upd 0 (upd 0 (upd 0 (fun i -> set 1 (without (field i 1) "q") i))))

(* The module [name], implemented by [Id Z], made [Id target]: the
   expression applies the alias Id to the path of Z, which is the library's
   path dotted with Z. *)
let identity_of root name target =
  let what = name ^ "'s expression" in
  let head, z = apply what (no_functor what (expression name (module_of root name))) in
  ignore (ident (what ^ "'s functor") head);
  if not (mp_is_dot "Z" z) then fail "%s does not apply Id to Z" what;
  let file = field z 0 in
  expect ~size:1 "the library's path (MPfile)" 0 file;
  set_expression root name (me_no_functor (me_apply head (dot file target)))

(* The alias E := X in the type of the declared module D made E := D.E,
   which names itself: D's type is field 1 of its module_body, NoFunctor of
   the structure. *)
let declared_alias_cycle root =
  let dsig = sig_struc root "D" in
  let what = "D.E's expression" in
  let x = ident what (no_functor what (expression "D.E" (module_of dsig "E"))) in
  if not (mp_is_dot "X" x) then fail "%s is not the alias of X" what;
  let file = field x 0 in
  expect ~size:1 "the library's path (MPfile)" 0 file;
  let dsig = set_expression dsig "E" (me_no_functor (me_ident (dot (dot file "D") "E"))) in
  struc_update root "D" (upd 0 (upd 1 (set 0 dsig)))

let forge shape disk =
  let root = root_struc disk in
  let root =
    match shape with
    | "empty-body" -> say "forge: the body of FTh has no field q"; empty_body root
    | "self-identity" -> say "forge: R := Id R"; identity_of root "R" "R"
    | "identity-cycle" -> say "forge: Ping := Id Pong"; identity_of root "Ping" "Pong"
    | "declared-alias-cycle" -> say "forge: D.E := D.E"; declared_alias_cycle root
    | _ -> fail "unknown shape %s" shape
  in
  set_root_struc disk root;
  disk

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ shape; file ] -> rewrite_vo ~src:file ~dst:file [ "library", forge shape ]
  | _ ->
    prerr_endline "usage: forge.ml SHAPE FILE.vo";
    exit 2
