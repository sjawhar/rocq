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
     seal-stop       SealStop.vo (row S62), SealStopIn.vo (row V28) and
                     SealStopId.vo (rows V33 to V36): Rs := Id Z becomes
                     Rs := Id Rs.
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
     three_held      TableHeld.vo, row Y11: three's four forged entries on
                     TableHeld.v, where L holds the functor alias
                     H := N.FF, with L mapped to P := M.Id2 Tm instead of
                     Q.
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
     cacheseen       CacheSeen.vo, row K8: in the structure B, the sealed
                     alias K : KT := Placeholder becomes K := B, and the
                     sealed alias Q : AT := Z becomes Q := B.K.K.A, each
                     keeping its type and resolver.
     cacheseen_acyclic
                     CacheSeenA.vo (CacheSeen.v compiled as T.CacheSeenA),
                     row K8b: cacheseen's K := B alone, Q left the alias
                     of Z.
     active          Active.vo (row V12) and ActiveSealed.vo (row V13): in
                     D's type, the expressions X0 of X and Y0 of Y become
                     P.K and C.K, leaving their types and resolvers
                     unchanged.
     idcycle         IdCycle.vo, row V14: the alias X := X0 in the type of
                     the declared module D becomes X := R, where
                     R : S := Id D.X.
     copyarity       CopyArity.vo, row V17: in the stored type of the
                     sealed module O, the functor Sub.FF (X : E) : ST, which
                     Sub's type declares with no body, gets a second
                     parameter, Y : E, X's type with X renamed Y; O's
                     hidden Sub.FF and the applications of Sub.FF keep one
                     parameter, and each field keeps its body.
     copyarity_param CopyArityParam.vo, row V18: copyarity's forge, which
                     gives Sub.FF a second parameter Y : E in O's stored
                     type while the applications pass one, on
                     CopyArityParam.v, where E declares Parameter p : nat
                     and ST (X : E)'s q names X.p, so that q's declared type
                     names the unbound X.p.
     table_reject    TableReject.vo, row Y12: two's forged resolvers on M
                     and N (M mapped to Q := N.FF Z, N to P := M.Id2 Tm),
                     the same forged entry on the structure Mz, which holds
                     the functor Id2, mapping Mz to Zz := Ida C.S, where
                     N.FF's body holds R := Mz.Id2 Tv; then the ascribed
                     alias X : HX := X0 in the type of the declared module
                     D made X := Q.R.V, keeping X's type and resolver.
     memo-le-cycle   MemoLeCycle.vo, row V19: D1.P := SeedP becomes
                     D1.P := D2.Q and D2.Q := SeedQ becomes D2.Q := D1.P,
                     keeping both ascribed types and resolvers.
     memo-seen       MemoSeen.vo, row V20: the hidden K := Seed in the
                     sealed B's implementation becomes K := B, keeping
                     its private manifest type and B's public signature.
     memo-taint-le   MemoTaintLe.vo, row V21: B.K := SeedB becomes
                     B.K := B, keeping K's type BT, and M := SeedM
                     becomes M := B.K.K.K, keeping M's type MT.
     none-stack      NoneStack.vo, row V23: Z := SeedZ becomes Z := D.P,
                     Q := SeedQ becomes Q := Z.X, and the functor alias
                     P : PF := FSeed in D's type becomes P := Q.K, each
                     keeping its type. P's type is a functor's, so the
                     fields of Z, where the end of its chain is being
                     computed, are none, not P's strengthened into Z.
     declared-no-g   SealFb.vo (rows V24 to V27) and SealFbO.vo (rows V29
                     to V32): the result of the stored type of the declared
                     functor DF loses its field G, so no implementation and
                     no declared type gives O.G, where O : USG := DF N.
     chain           Chain.vo, row S63 (written by the test, n in the
                     thousands): for each i from 1 to n - 1, the delta
                     resolver of the structure X<i>, which holds the functor
                     FF and no constant, also maps X<i> to R<i+1>, where
                     R<i> := X<i>.FF Z: module-alias-delta's entry n - 1
                     times, so resolving R1 nests n resolutions, none a
                     repeat.
     dup-label       DupImpl.vo, row V44: in the implementation of the
                     sealed module M, whose type S declares a, the field b,
                     defined after a, is renamed a, so one structure holds
                     the label a twice: Definition a := ax1, then the
                     former b := ax2.
     refused-parent  RefText.vo, row V60: in the structure B, the sealed
                     alias K : KT := Placeholder becomes K := B, keeping
                     its type KT and resolver, so that the reading of
                     B.K.K is refused while B also declares the module D.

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

(* The alias [name] := [was] in the type of the declared module [decl] made
   the alias of the path [target] below the library: [decl]'s type is field 1
   of its module_body, NoFunctor of the structure. *)
let declared_alias root ~decl ~name ~was ~target =
  let dsig = sig_struc root decl in
  let what = decl ^ "." ^ name ^ "'s expression" in
  let x = ident what (no_functor what (expression (decl ^ "." ^ name) (module_of dsig name))) in
  if not (mp_is_dot was x) then fail "%s is not the alias of %s" what was;
  let file = field x 0 in
  expect ~size:1 "the library's path (MPfile)" 0 file;
  let dsig = set_expression dsig name (me_no_functor (me_ident (List.fold_left dot file target))) in
  set_sig_struc root decl dsig

(* The module [mb], named [what], whose implementation must be FullStruct. *)
let expect_fullstruct what mb =
  let i = impl_of mb in
  if not (Obj.is_int i && to_int i = 1) then fail "%s's implementation is %s, not FullStruct" what (impl_kind i)

(* The modules [names] of the structure [struc], each the alias of [target];
   [prefix] names [struc] in the messages. *)
let expect_alias_of ~prefix struc names target =
  List.iter (fun name ->
      let what = prefix ^ name ^ "'s expression" in
      let t = ident what (no_functor what (expression what (module_of struc name))) in
      if mp_compare t target <> 0 then
        fail "%s is the alias of %s, not of %s" what (mp_to_string t) (mp_to_string target))
    names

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

(* two's forged resolvers on M and N; Mz's resolver, mapping Mz to
   Zz := Ida C.S, where N.FF's body holds R := Mz.Id2 Tv; then D.X := Q.R.V
   in the type of the declared module D (keeping X's type and resolver),
   where R's type declares V. *)
let table_reject disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  let root = two disk root in
  let ff_sign = field (module_of (sig_struc root "N") "FF") 1 in
  expect ~size:3 "N.FF's signature (MoreFunctor)" 1 ff_sign;
  let ff_result = nofunctor "N.FF's result" (field ff_sign 2) in
  check_application ff_result lib "R" ~head:"Mz.Id2" ~arg:"Tv";
  check_application root lib "Zz" ~head:"Ida" ~arg:"C.S";
  let root = alias_delta lib_mp root ~name:"Mz" ~functor_label:"Id2" ~target:"Zz" in
  ignore (module_of (sig_struc ff_result "R") "V");
  declared_alias root ~decl:"D" ~name:"X" ~was:"X0" ~target:[ "Q"; "R"; "V" ]

(* The four forged entries of three (Three.v) and three_held (TableHeld.v):
   M (Id2) mapped to Q, N (FF) to A, K (G) to P, and L (H) to [l_target]. *)
let three ~l_target disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  check_application root lib "P" ~head:"M.Id2" ~arg:"Tm";
  check_application root lib "Q" ~head:"N.FF" ~arg:"Z";
  check_application root lib "A" ~head:"K.G" ~arg:"Z";
  check_application root lib "O" ~head:"L.H" ~arg:"Z";
  let root = alias_delta lib_mp root ~name:"M" ~functor_label:"Id2" ~target:"Q" in
  let root = alias_delta lib_mp root ~name:"N" ~functor_label:"FF" ~target:"A" in
  let root = alias_delta lib_mp root ~name:"K" ~functor_label:"G" ~target:"P" in
  alias_delta lib_mp root ~name:"L" ~functor_label:"H" ~target:l_target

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

(* The structure [b_struc] of the module at [b_mp], named [what], whose
   modules K and A are aliases of [placeholder], made K := B and
   A := B.K.K.A, with A's resolver also mapping B.A to B.K.K.A and, with
   [~k_alias], K's resolver also mapping B.K to B. *)
let growth_struc ~what ~b_mp ~placeholder ~k_alias b_struc =
  let k_mp = dot b_mp "K" and a_mp = dot b_mp "A" in
  let kka_mp = dot (dot k_mp "K") "A" in
  expect_alias_of ~prefix:(what ^ ".") b_struc [ "K"; "A" ] placeholder;
  let b_struc = set_expression b_struc "K" (me_no_functor (me_ident b_mp)) in
  let b_struc = set_expression b_struc "A" (me_no_functor (me_ident kka_mp)) in
  let delta name ~from ~to_ =
    map_in_resolver ~what:(what ^ "." ^ name) (field (module_of b_struc name) 3) ~from ~to_ in
  let a_reso = delta "A" ~from:a_mp ~to_:kka_mp in
  say "forge: %s.K := %s and %s.A := %s" what (mp_to_string b_mp) what (mp_to_string kka_mp);
  let b_struc =
    if k_alias then struc_update b_struc "K" (upd 0 (set 3 (delta "K" ~from:k_mp ~to_:b_mp)))
    else b_struc
  in
  struc_update b_struc "A" (upd 0 (set 3 a_reso))

(* The structure B of [root]: [growth_struc]. *)
let growth disk root =
  let lib_mp = lib_path disk in
  let b = module_of root "B" in
  expect_fullstruct "B" b;
  let b_struc =
    growth_struc ~what:"B" ~b_mp:(dot lib_mp "B") ~placeholder:(dot lib_mp "Placeholder")
      ~k_alias:false (nofunctor "module B" (field b 1))
  in
  set_sig_struc root "B" b_struc

(* The structure B in the body of the sealed functor F of [root]:
   [growth_struc] at F.B. F's implementation is Struct, whose structure is
   its body. *)
let growth_in_body ~k_alias disk root =
  let lib_mp = lib_path disk in
  let impl = impl_of (module_of root "F") in
  expect ~size:2 "F's implementation (Struct)" 1 impl;
  let body = field impl 1 in
  expect_fullstruct "F.B" (module_of body "B");
  let b_struc =
    growth_struc ~what:"F.B" ~b_mp:(dot (dot lib_mp "F") "B") ~placeholder:(dot lib_mp "Placeholder")
      ~k_alias (sig_struc body "B")
  in
  let body = set_sig_struc body "B" b_struc in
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
  expect_fullstruct "F" f;
  let sign = field f 1 in
  expect ~size:3 "F's signature (MoreFunctor)" 1 sign;
  let body = nofunctor "F's result" (field sign 2) in
  expect_alias_of ~prefix:"F." body [ "X"; "A" ] placeholder;
  let body = set_expression body "X" (me_no_functor (me_ident b_mp)) in
  let body = set_expression body "A" (me_no_functor (me_ident fxrc)) in
  say "forge: F.X := %s and F.A := %s" (mp_to_string b_mp) (mp_to_string fxrc);
  (* The fields 0 of SFBmodule, then field 1 of module_body, the signature,
     and its field 2, the result of MoreFunctor, NoFunctor of the body. *)
  struc_update root "F" (upd 0 (upd 1 (upd 2 (set 0 body))))

(* [root] with its structure B, which must be FullStruct, made to hold
   K := B where its module K is the alias of [was], K's type kept. *)
let b_k_is_b disk root ~was =
  let lib_mp = lib_path disk in
  let b_mp = dot lib_mp "B" in
  expect_fullstruct "B" (module_of root "B");
  let b_struc = sig_struc root "B" in
  expect_alias_of ~prefix:"B." b_struc [ "K" ] (dot lib_mp was);
  set_sig_struc root "B" (set_expression b_struc "K" (me_no_functor (me_ident b_mp)))

(* [b_k_is_b] with K of type BT the alias of P, and the module R := B.FF Z
   made R := B.K.K.FF Z. *)
let c7 disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  let kkff = dot (dot (dot (dot lib_mp "B") "K") "K") "FF" in
  let root = b_k_is_b disk root ~was:"P" in
  check_application root lib "R" ~head:"B.FF" ~arg:"Z";
  let _, z = apply "R's expression" (no_functor "R's expression" (expression "R" (module_of root "R"))) in
  say "forge: B.K := %s and R := %s Z" (mp_to_string (dot lib_mp "B")) (mp_to_string kkff);
  set_expression root "R" (me_no_functor (me_apply (me_ident kkff) z))

(* [b_k_is_b] with K of type KT the alias of Placeholder; and, where
   [cyclic], the module Q, of type AT, the alias of Z, made Q := B.K.K.A.
   Types and resolvers are kept. *)
let cacheseen ~cyclic disk root =
  let lib_mp = lib_path disk in
  let b_mp = dot lib_mp "B" in
  let bkka = dot (dot (dot b_mp "K") "K") "A" in
  expect_alias_of ~prefix:"" root [ "Q" ] (dot lib_mp "Z");
  let root = b_k_is_b disk root ~was:"Placeholder" in
  if cyclic then begin
    say "forge: B.K := %s and Q := %s" (mp_to_string b_mp) (mp_to_string bkka);
    set_expression root "Q" (me_no_functor (me_ident bkka))
  end
  else begin
    say "forge: B.K := %s" (mp_to_string b_mp);
    root
  end

(* The type of the sealed module O of [root], whose declared module Sub
   declares the functor FF (X : E) with no body, with FF given a second
   parameter: MoreFunctor (X, E, NoFunctor ST) made MoreFunctor (X, E,
   MoreFunctor (Y, E', NoFunctor ST)). Y is X's bound name with the
   identifier Y: the same int and dirpath, which MBId.compare tells apart
   by the identifier. E' is X's type, with its resolver's root, where it is
   MPbound X, made MPbound Y. Without [~x_const], X's type must declare
   nothing. With [~x_const], X's type must declare only that constant, its
   resolver must map no names, and FF's result must name X.<x_const>. O's
   implementation, whose Sub.FF must take one parameter, is kept, and so is
   R2 := N2.FF Z, whose expression must apply a functor FF to one argument. *)
let copyarity ?x_const root =
  let what = "R2's expression" in
  let head, _ = apply what (no_functor what (expression "R2" (module_of root "R2"))) in
  let f = ident (what ^ "'s functor") head in
  if not (mp_is_dot "FF" f) then fail "%s applies %s, not a functor FF" what (mp_to_string f);
  let oi = impl_of (module_of root "O") in
  expect ~size:2 "O's implementation (Struct)" 1 oi;
  let hidden = field (module_of (sig_struc (field oi 1) "Sub") "FF") 1 in
  expect ~size:3 "the signature of O's hidden Sub.FF (MoreFunctor)" 1 hidden;
  ignore (nofunctor "the result of O's hidden Sub.FF" (field hidden 2));
  let o_struc = sig_struc root "O" in
  let sub_struc = sig_struc o_struc "Sub" in
  let ff = module_of sub_struc "FF" in
  let fi = impl_of ff in
  if not (Obj.is_int fi && to_int fi = 0) then
    fail "Sub.FF in O's type has a %s implementation, not Abstract" (impl_kind fi);
  let sign = field ff 1 in
  expect ~size:3 "the signature of Sub.FF in O's type (MoreFunctor)" 1 sign;
  let x = field sign 0 and e = field sign 1 and result = field sign 2 in
  let res_struc = nofunctor "the result of Sub.FF in O's type" result in
  expect ~size:3 "Sub.FF's parameter (a bound name)" 0 x;
  if not (String.equal (to_str (field x 1)) "X") then
    fail "Sub.FF's parameter in O's type is %s, not X" (to_str (field x 1));
  expect ~size:4 "X's type (module_type_body)" 0 e;
  let x_fields = nofunctor "X's type" (field e 1) in
  let reso = field e 3 in
  expect ~size:3 "the delta resolver of X's type" 0 reso;
  let y = block 0 [| field x 0; Obj.repr "Y"; field x 2 |] in
  let x_mp = block 1 [| x |] and y_mp = block 1 [| y |] in
  (match x_const with
   | None -> if is_block x_fields then fail "X's type declares fields"
   | Some p ->
     (match list_of x_fields with
      | [ it ] when String.equal (item_label it) p -> ignore (constant_of x_fields p)
      | _ -> fail "X's type does not declare only the constant %s" p);
     if is_block (field reso 1) || is_block (field reso 2) then
       fail "the delta resolver of X's type maps names";
     ignore (find_kn res_struc ~label:p ~in_mp:(fun mp -> mp_compare mp x_mp = 0)));
  let e' = if mp_compare (field reso 0) x_mp = 0 then set 3 (set 0 y_mp reso) e else e in
  say "forge: Sub.FF in O's type takes %s : E, then %s : E, whose type's resolver has the root %s; \
       O's hidden Sub.FF takes one parameter"
    (mp_to_string x_mp) (mp_to_string y_mp) (mp_to_string (field (field e' 3) 0));
  let sign = block 1 [| x; e; block 1 [| y; e'; result |] |] in
  (* The fields 0 of SFBmodule and 1 of FF's module_body, its type. *)
  let sub_struc = struc_update sub_struc "FF" (upd 0 (set 1 sign)) in
  set_sig_struc root "O" (set_sig_struc o_struc "Sub" sub_struc)

let memo_le_cycle root =
  let root = declared_alias root ~decl:"D1" ~name:"P" ~was:"SeedP" ~target:[ "D2"; "Q" ] in
  declared_alias root ~decl:"D2" ~name:"Q" ~was:"SeedQ" ~target:[ "D1"; "P" ]

(* The declared functor [name], whose stored type is a functor's whose
   result declares [label], made one whose result does not: the fields 0 of
   SFBmodule and 1 of [name]'s module_body, its type, MoreFunctor of the
   parameter, its type and the result, NoFunctor of the structure. *)
let declared_without root ~name ~label =
  let mb = module_of root name in
  let i = impl_of mb in
  if not (Obj.is_int i && to_int i = 0) then fail "%s's implementation is %s, not Abstract" name (impl_kind i);
  let sign = field mb 1 in
  expect ~size:3 (name ^ "'s type (MoreFunctor)") 1 sign;
  let res = nofunctor ("the result of " ^ name ^ "'s type") (field sign 2) in
  struc_update root name (upd 0 (set 1 (set 2 (block 0 [| without res label |]) sign)))

let memo_seen disk root =
  let lib_mp = lib_path disk in
  let impl = impl_of (module_of root "B") in
  expect ~size:2 "B's implementation (Struct)" 1 impl;
  let body = field impl 1 in
  expect_alias_of ~prefix:"B." body [ "K" ] (dot lib_mp "Seed");
  let body = set_expression body "K" (me_no_functor (me_ident (dot lib_mp "B"))) in
  struc_update root "B" (upd 0 (upd 0 (upd 0 (set 1 body))))

let memo_taint_le disk root =
  let lib_mp = lib_path disk in
  let bkkk = dot (dot (dot (dot lib_mp "B") "K") "K") "K" in
  let root = b_k_is_b disk root ~was:"SeedB" in
  expect_alias_of ~prefix:"" root [ "M" ] (dot lib_mp "SeedM");
  say "forge: B.K := %s and M := %s" (mp_to_string (dot lib_mp "B")) (mp_to_string bkkk);
  set_expression root "M" (me_no_functor (me_ident bkkk))

let none_stack disk root =
  let lib_mp = lib_path disk in
  let p = dot (dot lib_mp "D") "P" and zx = dot (dot lib_mp "Z") "X" in
  expect ~size:3 "D.P's type (MoreFunctor)" 1 (field (module_of (sig_struc root "D") "P") 1);
  expect ~size:3 "Z.X's type (MoreFunctor)" 1 (field (module_of (sig_struc root "Z") "X") 1);
  expect_alias_of ~prefix:"" root [ "Z" ] (dot lib_mp "SeedZ");
  expect_alias_of ~prefix:"" root [ "Q" ] (dot lib_mp "SeedQ");
  let root = declared_alias root ~decl:"D" ~name:"P" ~was:"FSeed" ~target:[ "Q"; "K" ] in
  say "forge: Z := %s, Q := %s and D.P := %s.Q.K" (mp_to_string p) (mp_to_string zx)
    (mp_to_string lib_mp);
  set_expression (set_expression root "Z" (me_no_functor (me_ident p))) "Q"
    (me_no_functor (me_ident zx))

(* [chain]: n is the largest i of the library's modules X<i>, and every
   forged module is checked as [alias_delta] checks X. One pass over the
   structure, since n is in the thousands. *)
let chain disk root =
  let lib_mp = lib_path disk in
  let lib = mp_to_string lib_mp in
  let index l =
    if String.length l > 1 && l.[0] = 'X' then int_of_string_opt (String.sub l 1 (String.length l - 1))
    else None
  in
  let items = list_of root in
  let n =
    List.fold_left (fun n it -> match index (item_label it) with Some i -> max n i | None -> n) 0 items
  in
  if n < 2 then fail "the library holds no modules X1 and X2";
  check_application root lib "R1" ~head:"X1.FF" ~arg:"Z";
  check_application root lib (Printf.sprintf "R%d" n) ~head:(Printf.sprintf "X%d.FF" n) ~arg:"Z";
  let forged = ref 0 in
  let edit it =
    let name = item_label it in
    match index name with
    | Some i when i >= 1 && i < n ->
      let sfb = item_field it in
      expect ~size:1 ("field " ^ name ^ " (a module)") 3 sfb;
      let x = field sfb 0 in
      expect_fullstruct name x;
      let struc = nofunctor ("module " ^ name) (field x 1) in
      List.iter (fun it ->
          if tag (item_field it) = 0 then fail "%s declares the constant %s" name (item_label it))
        (list_of struc);
      expect ~size:3 (name ^ ".FF's signature (MoreFunctor)") 1 (field (module_of struc "FF") 1);
      let target = dot lib_mp (Printf.sprintf "R%d" (i + 1)) in
      let reso = map_in_resolver ~what:name (field x 3) ~from:(dot lib_mp name) ~to_:target in
      incr forged;
      upd 1 (upd 0 (set 3 reso)) it
    | Some _ | None -> it
  in
  let root = List.fold_right (fun it tl -> block 0 [| edit it; tl |]) items empty in
  if !forged <> n - 1 then fail "forged %d resolvers, not %d" !forged (n - 1);
  say "forge: X<i>'s resolver maps X<i> to R<i+1>, for i from 1 to %d" (n - 1);
  root

(* [dup-label]: M's implementation is Struct, whose structure is field 1;
   the fields 0 of SFBmodule, of module_body and of the implementation
   wrapper lead to it, as in [empty_body]. *)
let dup_label root =
  let impl = impl_of (module_of root "M") in
  expect ~size:2 "M's implementation (Struct)" 1 impl;
  let body = field impl 1 in
  ignore (constant_of body "a");
  ignore (constant_of body "b");
  let body =
    map_list (fun it ->
        if String.equal (item_label it) "b" then block 0 [| Obj.repr "a"; item_field it |] else it)
      body
  in
  say "forge: M's implementation holds a twice, the second the former b";
  struc_update root "M" (upd 0 (upd 0 (upd 0 (set 1 body))))

let forge shape disk =
  let root = root_struc disk in
  let root =
    match shape with
    | "empty-body" -> say "forge: the body of FTh has no field q"; empty_body root
    | "self-identity" -> say "forge: R := Id R"; identity_of root "R" "R"
    | "identity-cycle" -> say "forge: Ping := Id Pong"; identity_of root "Ping" "Pong"
    | "seal-stop" -> say "forge: Rs := Id Rs"; identity_of root "Rs" "Rs"
    | "declared-alias-cycle" ->
      say "forge: D.E := D.E"; declared_alias root ~decl:"D" ~name:"E" ~was:"X" ~target:[ "D"; "E" ]
    | "module-alias-delta" -> say "forge: X's resolver maps X to R"; module_alias_delta disk root
    | "two" -> say "forge: M's resolver maps M to Q, N's maps N to P"; two disk root
    | "three" ->
      say "forge: M's resolver maps M to Q, N's N to A, K's K to P, L's L to Q";
      three ~l_target:"Q" disk root
    | "three_held" ->
      say "forge: M's resolver maps M to Q, N's N to A, K's K to P, L's L to P";
      three ~l_target:"P" disk root
    | "held" ->
      say "forge: I's resolver maps I to Q, K's K to Q, M's M to P"; held disk root
    | "follow" ->
      say "forge: M's resolver maps M to X"; follow disk root
    | "growth" | "w2" -> growth disk root
    | "typed" -> growth_in_body ~k_alias:true disk root
    | "resolve" -> growth_in_body ~k_alias:false disk root
    | "outer" | "back" -> outer disk root
    | "c7" -> c7 disk root
    | "decl6w" ->
      say "forge: D.X := W"; declared_alias root ~decl:"D" ~name:"X" ~was:"W0" ~target:[ "W" ]
    | "decl6wk" ->
      say "forge: D.X := W.K"; declared_alias root ~decl:"D" ~name:"X" ~was:"W0" ~target:[ "W"; "K" ]
    | "cacheseen" -> cacheseen ~cyclic:true disk root
    | "cacheseen_acyclic" -> cacheseen ~cyclic:false disk root
    | "refused-parent" -> say "forge: B.K := B"; b_k_is_b disk root ~was:"Placeholder"
    | "active" ->
      say "forge: D.X := P.K and D.Y := C.K";
      let root = declared_alias root ~decl:"D" ~name:"X" ~was:"X0" ~target:[ "P"; "K" ] in
      declared_alias root ~decl:"D" ~name:"Y" ~was:"Y0" ~target:[ "C"; "K" ]
    | "idcycle" -> say "forge: D.X := R"; declared_alias root ~decl:"D" ~name:"X" ~was:"X0" ~target:[ "R" ]
    | "copyarity" -> copyarity root
    | "copyarity_param" -> copyarity ~x_const:"p" root
    | "table_reject" ->
      say "forge: M's resolver maps M to Q, N's maps N to P, Mz's maps Mz to Zz, and D.X := Q.R.V";
      table_reject disk root
    | "memo-le-cycle" -> say "forge: D1.P := D2.Q and D2.Q := D1.P"; memo_le_cycle root
    | "declared-no-g" -> say "forge: DF's type declares no G"; declared_without root ~name:"DF" ~label:"G"
    | "memo-seen" -> memo_seen disk root
    | "memo-taint-le" -> memo_taint_le disk root
    | "none-stack" -> none_stack disk root
    | "chain" -> chain disk root
    | "dup-label" -> dup_label root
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
