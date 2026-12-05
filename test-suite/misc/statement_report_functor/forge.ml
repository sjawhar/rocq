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
     module-alias-delta
                     Forged.vo, row S14: the delta resolver of the module
                     X, a structure that holds the functor FF and no
                     constant, maps the path of X to the path of R, where
                     R := X.FF Z. So Mod_subst.mp_is_alias (mod_delta X) X
                     holds and Mod_subst.mp_of_delta (mod_delta X) X is R,
                     while X's implementation stays a structure. Since X
                     declares no constant, the forged entry gives no
                     constant another canonical name.

   The helpers, and the value layouts they rely on, module expressions
   included, are those of misc/rocqchk_forge_lib.ml; FTh's implementation
   is Struct, whose structure is the functor's body. A delta resolver is
   [root; module map; kernel-name map]; the module map is a ModPath.Map,
   whose order is ModPath.compare of kernel/names.ml, written out below,
   since the map may already hold entries. Each block is checked to have
   the expected shape before it is used.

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

(* DirPath.compare: List.compare Id.compare, on the stored (reversed) list. *)
let dp_compare a b =
  List.compare String.compare (List.map to_str (list_of a)) (List.map to_str (list_of b))

(* MBId.compare: the int, then the identifier, then the dirpath. *)
let mbid_compare a b =
  if a == b then 0
  else
    let c = compare (to_int (field a 0)) (to_int (field b 0)) in
    if c <> 0 then c
    else
      let c = String.compare (to_str (field a 1)) (to_str (field b 1)) in
      if c <> 0 then c else dp_compare (field a 2) (field b 2)

(* ModPath.compare: labels first when both are MPdot. *)
let rec mp_compare a b =
  if a == b then 0
  else
    match tag a, tag b with
    | 0, 0 -> dp_compare (field a 0) (field b 0)
    | 1, 1 -> mbid_compare (field a 0) (field b 0)
    | 2, 2 ->
      let c = String.compare (to_str (field a 1)) (to_str (field b 1)) in
      if c <> 0 then c else mp_compare (field a 0) (field b 0)
    | 0, _ -> -1
    | 1, 0 -> 1
    | 1, _ -> -1
    | _, _ -> 1

(* Whether [p] is [q] or a prefix of it (ModPath.subpath p q). *)
let rec mp_subpath p q =
  mp_compare p q = 0 || (tag q = 2 && mp_subpath p (field q 0))

let module_alias_delta disk root =
  let lib_dp = field (field disk 0) 0 in
  let lib = dp_to_string lib_dp in
  let lib_mp = block 0 [| lib_dp |] in
  let x_mp = dot lib_mp "X" and r_mp = dot lib_mp "R" in
  (* X: a structure, not a functor, holding the functor FF. *)
  let x = module_of root "X" in
  let xi = impl_of x in
  if is_block xi && tag xi = 0 then fail "X's implementation is Algebraic, not a structure";
  if Obj.is_int xi && to_int xi = 0 then fail "X's implementation is Abstract, not a structure";
  let ff = module_of (nofunctor "module X" (field x 1)) "FF" in
  expect ~size:3 "FF's signature (MoreFunctor)" 1 (field ff 1);
  (* R: the application X.FF Z. *)
  let what = "R's expression" in
  let head, z = apply what (no_functor what (expression "R" (module_of root "R"))) in
  let f = ident (what ^ "'s functor") head in
  if not (String.equal (mp_to_string f) (lib ^ ".X.FF")) then
    fail "%s applies %s, not %s.X.FF" what (mp_to_string f) lib;
  if not (String.equal (mp_to_string z) (lib ^ ".Z")) then
    fail "%s applies X.FF to %s, not %s.Z" what (mp_to_string z) lib;
  (* X's resolver: [root; module map; kernel-name map]. Its root must be a
     prefix of X's path, so that the entry X |-> R keeps the resolver's
     invariant. *)
  let reso = field x 3 in
  expect ~size:3 "X's delta resolver" 0 reso;
  let reso_root = field reso 0 in
  if not (mp_subpath reso_root x_mp) then
    fail "X's resolver has the root %s, which is not a prefix of %s.X" (mp_to_string reso_root) lib;
  (match map_find mp_compare x_mp (field reso 1) with
   | Some t -> fail "X's resolver already maps %s.X to %s" lib (mp_to_string t)
   | None -> ());
  let reso = upd 1 (map_add mp_compare x_mp r_mp) reso in
  (match map_find mp_compare x_mp (field reso 1) with
   | Some t when mp_compare t r_mp = 0 -> ()
   | Some t -> fail "the forged resolver maps %s.X to %s" lib (mp_to_string t)
   | None -> fail "the forged resolver does not map %s.X" lib);
  say "forge: X's resolver (root %s) maps %s to %s" (mp_to_string reso_root)
    (mp_to_string x_mp) (mp_to_string r_mp);
  (* The fields 0 of SFBmodule, then field 3, the delta resolver, of X's
     module_body. *)
  struc_update root "X" (upd 0 (set 3 reso))

let forge shape disk =
  let root = root_struc disk in
  let root =
    match shape with
    | "empty-body" -> say "forge: the body of FTh has no field q"; empty_body root
    | "self-identity" -> say "forge: R := Id R"; identity_of root "R" "R"
    | "identity-cycle" -> say "forge: Ping := Id Pong"; identity_of root "Ping" "Pong"
    | "declared-alias-cycle" -> say "forge: D.E := D.E"; declared_alias_cycle root
    | "module-alias-delta" -> say "forge: X's resolver maps X to R"; module_alias_delta disk root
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
