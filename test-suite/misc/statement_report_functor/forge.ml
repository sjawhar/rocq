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
     two             Two.vo, rows S15 to S19: the same forged entry twice,
                     the resolver of the structure M, which holds the
                     functor Id2, mapping M to Q, where Q := N.FF Z, and
                     that of the structure N, which holds FF, mapping N
                     to P, where P := M.Id2 Tm.
     three           Three.vo, rows S20 to S26: the same forged entry four
                     times, M (which holds Id2) mapped to Q := N.FF Z, N
                     (FF) to A := K.G Z, K (G) to P := M.Id2 Tm, and L (H)
                     to Q, where O := L.H Z.
     held            Held.vo, rows S27 to S34: I (IdU) and K (G) mapped
                     to Q := M.FF Z, and M (FF) to P := U.V.Id2 Tm.
     follow          Follow.vo, rows S35 to S42: M (Id2) mapped to
                     X := Id3 P.Sub.Y, where P := M.Id2 Tm.
     growth          Growth.vo, rows S44 to S47: in the structure B, the
                     aliases K and A of Placeholder become K := B and
                     A := B.K.K.A, and A's resolver maps B.A to B.K.K.A.
                     Each read of B.K...K strengthens B into that path, so
                     A there names a path two labels longer each time.
     typed           Typed.vo, rows S48 to S51: in the body of the sealed
                     functor F, the structure B's aliases K and A of
                     Placeholder become K := F.B and A := F.B.K.K.A, and
                     the resolvers of K and A map F.B.K to F.B and F.B.A
                     to F.B.K.K.A: growth's shape, read in the application
                     R := F Z.
     resolve         Resolve.vo, rows S52 to S55: typed's shape, with K's
                     resolver left as it is, so that K is no kernel alias.
     outer           Outer.vo, row S56: in the body of the functor F, the
                     aliases X and A of Placeholder become X := B and
                     A := F.X.R.C, where B.R := F Z.
     back            Back.vo, rows S57 to S61: outer's forge on Back.v.
     w2              W2.vo, rows W2 and W2b: growth's forge on W2.v.
     c7              C7.vo, row V7: in the structure B, the sealed alias
                     K : BT := P becomes K := B, keeping its type BT, and
                     R := B.FF Z becomes R := B.K.K.FF Z.
     decl6w          Decl6w.vo (Decl6.v compiled as T.Decl6w), row K6: the
                     alias X := W0 in the type of the declared module D
                     becomes X := W, where W := D.X.
     decl6wk         Decl6wk.vo, row K7: decl6w's forge with X := W.K.

   The helpers, and the value layouts they rely on, module expressions
   included, are those of misc/rocqchk_forge_lib.ml; FTh's implementation
   is Struct, whose structure is the functor's body. A delta resolver is
   [root; module map; kernel-name map]; the module map is a ModPath.Map,
   whose order is ModPath.compare in kernel/names.ml. The mp_compare in
   misc/rocqchk_forge_lib.ml writes it out; the map may hold entries. Each
   block is checked to have the expected shape before it is used.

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

(* The expression of the module [name] of [root], which must apply the
   functor at [lib].[head] to the module at [lib].[arg]. *)
let check_application root lib name ~head ~arg =
  let what = name ^ "'s expression" in
  let h, a = apply what (no_functor what (expression name (module_of root name))) in
  let f = mp_to_string (ident (what ^ "'s functor") h) and a = mp_to_string a in
  if not (String.equal f (lib ^ "." ^ head)) then fail "%s applies %s, not %s.%s" what f lib head;
  if not (String.equal a (lib ^ "." ^ arg)) then
    fail "%s applies %s.%s to %s, not %s.%s" what lib head a lib arg

(* The delta resolver [reso] of the module [what], [root; module map;
   kernel-name map], also mapping [from] to [to_]. Its root must be a prefix
   of [from], so that the new entry keeps the resolver's invariant, and it
   must not map [from] yet. *)
let map_in_resolver ~what reso ~from ~to_ =
  expect ~size:3 (what ^ "'s delta resolver") 0 reso;
  let reso_root = field reso 0 in
  if not (mp_subpath reso_root from) then
    fail "%s's resolver has the root %s, which is not a prefix of %s" what
      (mp_to_string reso_root) (mp_to_string from);
  (match map_find mp_compare from (field reso 1) with
   | Some t -> fail "%s's resolver already maps %s to %s" what (mp_to_string from) (mp_to_string t)
   | None -> ());
  let reso = upd 1 (map_add mp_compare from to_) reso in
  (match map_find mp_compare from (field reso 1) with
   | Some t when mp_compare t to_ = 0 -> ()
   | Some t -> fail "the forged resolver maps %s to %s" (mp_to_string from) (mp_to_string t)
   | None -> fail "the forged resolver does not map %s" (mp_to_string from));
  say "forge: %s's resolver (root %s) maps %s to %s" what (mp_to_string reso_root)
    (mp_to_string from) (mp_to_string to_);
  reso

(* [root] with the delta resolver of its module [name], a structure, not a
   functor, that holds the functor [functor_label] and no constant, also
   mapping the path of [name] to that of the module [target]. *)
let alias_delta lib_mp root ~name ~functor_label ~target =
  let x_mp = dot lib_mp name and t_mp = dot lib_mp target in
  let x = module_of root name in
  let xi = impl_of x in
  if is_block xi && tag xi = 0 then fail "%s's implementation is Algebraic, not a structure" name;
  if Obj.is_int xi && to_int xi = 0 then fail "%s's implementation is Abstract, not a structure" name;
  let struc = nofunctor ("module " ^ name) (field x 1) in
  List.iter (fun it ->
      if tag (item_field it) = 0 then fail "%s declares the constant %s" name (item_label it))
    (list_of struc);
  let f = module_of struc functor_label in
  expect ~size:3 (functor_label ^ "'s signature (MoreFunctor)") 1 (field f 1);
  let reso = map_in_resolver ~what:name (field x 3) ~from:x_mp ~to_:t_mp in
  (* The fields 0 of SFBmodule, then field 3, the delta resolver, of the
     module_body of [name]. *)
  struc_update root name (upd 0 (set 3 reso))

(* The path of the library. *)
let lib_path disk = block 0 [| field (field disk 0) 0 |]

let module_alias_delta disk root =
  let lib_mp = lib_path disk in
  check_application root (mp_to_string lib_mp) "R" ~head:"X.FF" ~arg:"Z";
  alias_delta lib_mp root ~name:"X" ~functor_label:"FF" ~target:"R"

let two disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  check_application root lib "P" ~head:"M.Id2" ~arg:"Tm";
  check_application root lib "Q" ~head:"N.FF" ~arg:"Z";
  let root = alias_delta lib_mp root ~name:"M" ~functor_label:"Id2" ~target:"Q" in
  alias_delta lib_mp root ~name:"N" ~functor_label:"FF" ~target:"P"

let three disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  check_application root lib "P" ~head:"M.Id2" ~arg:"Tm";
  check_application root lib "Q" ~head:"N.FF" ~arg:"Z";
  check_application root lib "A" ~head:"K.G" ~arg:"Z";
  check_application root lib "O" ~head:"L.H" ~arg:"Z";
  let root = alias_delta lib_mp root ~name:"M" ~functor_label:"Id2" ~target:"Q" in
  let root = alias_delta lib_mp root ~name:"N" ~functor_label:"FF" ~target:"A" in
  let root = alias_delta lib_mp root ~name:"K" ~functor_label:"G" ~target:"P" in
  alias_delta lib_mp root ~name:"L" ~functor_label:"H" ~target:"Q"

let held disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  check_application root lib "U" ~head:"I.IdU" ~arg:"TmV";
  check_application root lib "W" ~head:"K.G" ~arg:"Z";
  check_application root lib "P" ~head:"U.V.Id2" ~arg:"Tm";
  check_application root lib "Q" ~head:"M.FF" ~arg:"Z";
  let root = alias_delta lib_mp root ~name:"I" ~functor_label:"IdU" ~target:"Q" in
  let root = alias_delta lib_mp root ~name:"K" ~functor_label:"G" ~target:"Q" in
  alias_delta lib_mp root ~name:"M" ~functor_label:"FF" ~target:"P"

let follow disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  check_application root lib "P" ~head:"M.Id2" ~arg:"Tm";
  check_application root lib "X" ~head:"Id3" ~arg:"P.Sub.Y";
  alias_delta lib_mp root ~name:"M" ~functor_label:"Id2" ~target:"X"

(* The structure B of [root], whose modules K and A are aliases of
   Placeholder, made K := B and A := B.K.K.A, with A's resolver also
   mapping B.A to B.K.K.A. *)
let growth disk root =
  let lib_mp = lib_path disk in
  let b_mp = dot lib_mp "B" and placeholder = dot lib_mp "Placeholder" in
  let a_mp = dot b_mp "A" and kka_mp = dot (dot (dot b_mp "K") "K") "A" in
  let b = module_of root "B" in
  let bi = impl_of b in
  if not (Obj.is_int bi && to_int bi = 1) then fail "B's implementation is %s, not FullStruct" (impl_kind bi);
  let b_struc = nofunctor "module B" (field b 1) in
  List.iter (fun name ->
      let what = "B." ^ name ^ "'s expression" in
      let target = ident what (no_functor what (expression what (module_of b_struc name))) in
      if mp_compare target placeholder <> 0 then
        fail "%s is the alias of %s, not of %s" what (mp_to_string target) (mp_to_string placeholder))
    [ "K"; "A" ];
  let b_struc = set_expression b_struc "K" (me_no_functor (me_ident b_mp)) in
  let b_struc = set_expression b_struc "A" (me_no_functor (me_ident kka_mp)) in
  let reso = map_in_resolver ~what:"B.A" (field (module_of b_struc "A") 3) ~from:a_mp ~to_:kka_mp in
  say "forge: B.K := %s and B.A := %s" (mp_to_string b_mp) (mp_to_string kka_mp);
  let b_struc = struc_update b_struc "A" (upd 0 (set 3 reso)) in
  struc_update root "B" (upd 0 (upd 1 (set 0 b_struc)))

(* The sealed functor F of [root], whose body holds the structure B with
   the aliases K and A of Placeholder, with B.K := F.B and B.A := F.B.K.K.A,
   and the resolver of B.A also mapping F.B.A to F.B.K.K.A; with
   [~k_alias], B.K's resolver also maps F.B.K to F.B. F's implementation is
   Struct, whose structure is its body. *)
let growth_in_body ~k_alias disk root =
  let lib_mp = lib_path disk in
  let placeholder = dot lib_mp "Placeholder" in
  let b_mp = dot (dot lib_mp "F") "B" in
  let k_mp = dot b_mp "K" and a_mp = dot b_mp "A" in
  let kka_mp = dot (dot k_mp "K") "A" in
  let impl = impl_of (module_of root "F") in
  expect ~size:2 "F's implementation (Struct)" 1 impl;
  let body = field impl 1 in
  let bi = impl_of (module_of body "B") in
  if not (Obj.is_int bi && to_int bi = 1) then fail "F.B's implementation is %s, not FullStruct" (impl_kind bi);
  let b_struc = sig_struc body "B" in
  List.iter (fun name ->
      let what = "F.B." ^ name ^ "'s expression" in
      let target = ident what (no_functor what (expression what (module_of b_struc name))) in
      if mp_compare target placeholder <> 0 then
        fail "%s is the alias of %s, not of %s" what (mp_to_string target) (mp_to_string placeholder))
    [ "K"; "A" ];
  let b_struc = set_expression b_struc "K" (me_no_functor (me_ident b_mp)) in
  let b_struc = set_expression b_struc "A" (me_no_functor (me_ident kka_mp)) in
  let delta name ~from ~to_ =
    map_in_resolver ~what:("F.B." ^ name) (field (module_of b_struc name) 3) ~from ~to_ in
  let a_reso = delta "A" ~from:a_mp ~to_:kka_mp in
  say "forge: F.B.K := %s and F.B.A := %s" (mp_to_string b_mp) (mp_to_string kka_mp);
  let b_struc =
    if k_alias then struc_update b_struc "K" (upd 0 (set 3 (delta "K" ~from:k_mp ~to_:b_mp)))
    else b_struc
  in
  let b_struc = struc_update b_struc "A" (upd 0 (set 3 a_reso)) in
  let body = struc_update body "B" (upd 0 (upd 1 (set 0 b_struc))) in
  (* The fields 0 of SFBmodule, of module_body and of the implementation
     wrapper, then the structure, field 1 of Struct. *)
  struc_update root "F" (upd 0 (upd 0 (upd 0 (set 1 body))))

(* The functor F of [root], declared with no type (its implementation is
   FullStruct, its body the result of its signature), whose aliases X and
   A of Placeholder become X := B and A := F.X.R.C. *)
let outer disk root =
  let lib_mp = lib_path disk in
  let placeholder = dot lib_mp "Placeholder" in
  let b_mp = dot lib_mp "B" in
  let fxrc = dot (dot (dot (dot lib_mp "F") "X") "R") "C" in
  let f = module_of root "F" in
  let fi = impl_of f in
  if not (Obj.is_int fi && to_int fi = 1) then fail "F's implementation is %s, not FullStruct" (impl_kind fi);
  let sign = field f 1 in
  expect ~size:3 "F's signature (MoreFunctor)" 1 sign;
  let body = nofunctor "F's result" (field sign 2) in
  List.iter (fun name ->
      let what = "F." ^ name ^ "'s expression" in
      let target = ident what (no_functor what (expression what (module_of body name))) in
      if mp_compare target placeholder <> 0 then
        fail "%s is the alias of %s, not of %s" what (mp_to_string target) (mp_to_string placeholder))
    [ "X"; "A" ];
  let body = set_expression body "X" (me_no_functor (me_ident b_mp)) in
  let body = set_expression body "A" (me_no_functor (me_ident fxrc)) in
  say "forge: F.X := %s and F.A := %s" (mp_to_string b_mp) (mp_to_string fxrc);
  (* The fields 0 of SFBmodule, then field 1 of module_body, the signature,
     and its field 2, the result of MoreFunctor, NoFunctor of the body. *)
  struc_update root "F" (upd 0 (upd 1 (upd 2 (set 0 body))))

(* The structure B of [root], whose module K, of type BT, is the alias of
   P, made K := B, its type kept; and the module R := B.FF Z made
   R := B.K.K.FF Z. *)
let c7 disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  let b_mp = dot lib_mp "B" in
  let kkff = dot (dot (dot b_mp "K") "K") "FF" in
  let b = module_of root "B" in
  let bi = impl_of b in
  if not (Obj.is_int bi && to_int bi = 1) then fail "B's implementation is %s, not FullStruct" (impl_kind bi);
  let b_struc = nofunctor "module B" (field b 1) in
  let what = "B.K's expression" in
  let target = ident what (no_functor what (expression what (module_of b_struc "K"))) in
  if mp_compare target (dot lib_mp "P") <> 0 then
    fail "%s is the alias of %s, not of %s.P" what (mp_to_string target) lib;
  check_application root lib "R" ~head:"B.FF" ~arg:"Z";
  let b_struc = set_expression b_struc "K" (me_no_functor (me_ident b_mp)) in
  let _, z = apply "R's expression" (no_functor "R's expression" (expression "R" (module_of root "R"))) in
  say "forge: B.K := %s and R := %s Z" (mp_to_string b_mp) (mp_to_string kkff);
  let root = struc_update root "B" (upd 0 (upd 1 (set 0 b_struc))) in
  set_expression root "R" (me_no_functor (me_apply (me_ident kkff) z))

(* The alias X := W0 in the type of the declared module D made the alias of
   the path [target] below the library: D's type is field 1 of its
   module_body, NoFunctor of the structure. *)
let declared_alias_to root target =
  let dsig = sig_struc root "D" in
  let what = "D.X's expression" in
  let x = ident what (no_functor what (expression "D.X" (module_of dsig "X"))) in
  if not (mp_is_dot "W0" x) then fail "%s is not the alias of W0" what;
  let file = field x 0 in
  expect ~size:1 "the library's path (MPfile)" 0 file;
  let dsig = set_expression dsig "X" (me_no_functor (me_ident (List.fold_left dot file target))) in
  struc_update root "D" (upd 0 (upd 1 (set 0 dsig)))

let forge shape disk =
  let root = root_struc disk in
  let root =
    match shape with
    | "empty-body" -> say "forge: the body of FTh has no field q"; empty_body root
    | "self-identity" -> say "forge: R := Id R"; identity_of root "R" "R"
    | "identity-cycle" -> say "forge: Ping := Id Pong"; identity_of root "Ping" "Pong"
    | "declared-alias-cycle" -> say "forge: D.E := D.E"; declared_alias_cycle root
    | "module-alias-delta" -> say "forge: X's resolver maps X to R"; module_alias_delta disk root
    | "two" -> say "forge: M's resolver maps M to Q, N's maps N to P"; two disk root
    | "three" ->
      say "forge: M's resolver maps M to Q, N's N to A, K's K to P, L's L to Q"; three disk root
    | "held" ->
      say "forge: I's resolver maps I to Q, K's K to Q, M's M to P"; held disk root
    | "follow" ->
      say "forge: M's resolver maps M to X"; follow disk root
    | "growth" | "w2" -> growth disk root
    | "typed" -> growth_in_body ~k_alias:true disk root
    | "resolve" -> growth_in_body ~k_alias:false disk root
    | "outer" | "back" -> outer disk root
    | "c7" -> c7 disk root
    | "decl6w" -> say "forge: D.X := W"; declared_alias_to root [ "W" ]
    | "decl6wk" -> say "forge: D.X := W.K"; declared_alias_to root [ "W"; "K" ]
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
