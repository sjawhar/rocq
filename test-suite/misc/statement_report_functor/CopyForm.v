(* Rows F269 to F279 of misc/statement_report_functor.sh, library
   T.CopyForm: each outcome of the decision whether the functor an
   application reaches is a copy of a sealed module's type, and the routes
   where the environment holds that functor only by a type. Each hidden body
   rests on its axiom a, except F278's.
   - F269 (a copy): the type UTS of the sealed Os writes Sub as a structure,
     Module Sub. Declare Module FF ... End Sub., so the environment holds
     Os.Sub as UTS writes it, under the sealed Os: Rs := Ns.FF Z, Ns := Os.Sub,
     names Rs.q, the field ST leaves without a body, and Rs.a, which the
     hidden Sub.FF reaches; Print Assumptions names Rs.a (pinned).
   - F270 (a copy, a module below its application): FF's result type RT
     declares the submodule Inner : ST, and Rn := Nn.FF Z, Nn := On.Sub, is
     read at Rn.Inner.q: the report names Rn.Inner.q and Rn.Inner.a; Print
     Assumptions names Rn.Inner.a (pinned).
   - F271 (a copy applied inside a sealed functor's body): the sealed H holds
     C := Ni.FF X and q := C.q, and Rh := H Z is read at Rh.q: the report
     names Rh.C.q, which ST leaves without a body in the copy's type, and
     Rh.C.a; Print Assumptions names Rh.C.a (pinned).
   - F272 (not a copy, the functor has a body): Ou is not sealed, and
     Ru := Ou.Sub.FF Z names Ru.a alone, as Print Assumptions does.
   - F273 (not a copy, the functor is declared directly in a sealed module
     whose implementation the environment holds, row F29's form): Rp :=
     Ps.FF Z names Rp.a alone, as Print Assumptions does.
   - F274 (not a copy, the environment holds no module at the functor): the
     type HT of the sealed Oh hides Hid, and Oh.R := Hid.FF Z is read in Oh's
     implementation: Oh.R.q names Oh.R.a alone, as Print Assumptions does.
   - F275 to F277 (the environment holds the functor only by a type): an
     Include of a bare functor (Nci includes Oi.Sub), an Include after an
     identity application (C2 includes C1 := IdU Oi.Sub) and an Include
     after a typed parameter (C3 includes Q1.Cp, Q1 := P1 Oi.Sub): the
     environment records the included functor at its own name, with no link
     to Oi's implementation, so the report names the field alone, as Print
     Assumptions does.
   - F278 (a copy whose owner lies in a functor's body): Og : UT in GO's
     body, read through RGO := GO Z, so the functor resolves to RGO.Og.Sub.FF,
     not to GO's own path: Rgo := NGO.FF Z, NGO := RGO.Og.Sub, names Rgo.q,
     where Print Assumptions is closed (pinned; Og's hidden q is 0).
   - F279 (a copy read through an alias of its application): Ral := Rs, and
     Ral.q, whose body the kernel gives as Rs.q, is read at Rs.q, the name
     of the copy's field in its application: the report names Rs.q and Rs.a,
     as on F269; Print Assumptions names Rs.a (pinned). *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.

Module Type UTS. Module Sub. Declare Module FF (X : FT) : ST. End Sub. End UTS.
Module Os : UTS.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Os.
Module Ns := Os.Sub.
Module Rs := Ns.FF Z.
Module Ral := Rs.

Module Type RT. Declare Module Inner : ST. End RT.
Module Type USUBR. Declare Module FF (X : FT) : RT. End USUBR.
Module Type UTR. Declare Module Sub : USUBR. End UTR.
Module On : UTR.
  Module Sub.
    Module FF (X : FT) : RT.
      Module Inner : ST. Axiom a : nat. Definition q := a. End Inner.
    End FF.
  End Sub.
End On.
Module Nn := On.Sub.
Module Rn := Nn.FF Z.

Module Oi : UT.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oi.
Module Ni := Oi.Sub.
Module H (X : FT) : ST. Module C := Ni.FF X. Definition q := C.q. End H.
Module Rh := H Z.

Module Ou.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Ou.
Module Ru := Ou.Sub.FF Z.

Module Type PT. Declare Module FF (X : FT) : ST. End PT.
Module Ps : PT. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Ps.
Module Rp := Ps.FF Z.

Module Type HT. Declare Module R : ST. End HT.
Module Oh : HT.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module R := Hid.FF Z.
End Oh.

Module Nci. Include Oi.Sub. End Nci.
Module Rci := Nci.FF Z.
Module IdU (X : USUB) := X.
Module C1 := IdU Oi.Sub.
Module C2. Include C1. End C2.
Module Ric := C2.FF Z.
Module P1 (S0 : USUB). Module Cp := S0. End P1.
Module Q1 := P1 Oi.Sub.
Module C3. Include Q1.Cp. End C3.
Module Rpc := C3.FF Z.

Module GO (Y : FT).
  Module Og : UT.
    Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  End Og.
End GO.
Module RGO := GO Z.
Module NGO := RGO.Og.Sub.
Module Rgo := NGO.FF Z.

Definition f269 : nat := Rs.q.
Definition f270 : nat := Rn.Inner.q.
Definition f271 : nat := Rh.q.
Definition f272 : nat := Ru.q.
Definition f273 : nat := Rp.q.
Definition f274 : nat := Oh.R.q.
Definition f275 : nat := Rci.q.
Definition f276 : nat := Ric.q.
Definition f277 : nat := Rpc.q.
Definition f278 : nat := Rgo.q.
Definition f279 : nat := Ral.q.
Print Assumptions f269.
Print Assumptions f270.
Print Assumptions f271.
Print Assumptions f272.
Print Assumptions f273.
Print Assumptions f274.
Print Assumptions f275.
Print Assumptions f276.
Print Assumptions f277.
Print Assumptions f278.
Print Assumptions f279.
