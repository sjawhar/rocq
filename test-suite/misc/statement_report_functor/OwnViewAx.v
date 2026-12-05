(* Rows F423 to F440 of misc/statement_report_functor.sh, library
   T.OwnViewAx: the shapes of OwnView.v whose FF defines q from the axiom
   a, or (F440) declares q with no definition (mod_impl.mli states the rule
   at Functor_body's copy). The walk reads Sub in the owner's type, a limit
   that fails closed, so F423 to F439 are copies and name a and the field
   q, where Print Assumptions names a alone (pinned): F423 to F426
   RHa<n> := Nha<n>.H Z, F427 to F430 Rga<n> := Nga<n>.G Z, F431 to F434
   Nra<n> : UTR, F435 to F438 Oda<n> := Nda<n>, and F439 Npa.c, whose Sub is
   a structure. F440: Npp.c is a copy too, whose field q FF declares with
   no definition, so it names Npp.R.q alone, the set Print Assumptions
   names. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Oua. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oua.
Module IdS (X : USUB) := X.
Module Type STR. Declare Module R : ST. End STR.
Module Type UTH. Declare Module Sub : USUB. Declare Module H (Y : FT) : STR. End UTH.
Module Nha1 : UTH. Include Oua. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nha1.
Module Nha2 : UTH. Module Sub := Oua.Sub. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nha2.
Module Nha3 : UTH. Module Sub := IdS Oua.Sub. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nha3.
Module Nha4 : UTH.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module H (Y : FT). Module R := Sub.FF Y. End H.
End Nha4.
Module RHa1 := Nha1.H Z.
Module RHa2 := Nha2.H Z.
Module RHa3 := Nha3.H Z.
Module RHa4 := Nha4.H Z.
Module Type GT. Declare Module C : ST. End GT.
Module Type UTG. Declare Module Sub : USUB. Declare Module G (X : FT) : GT. End UTG.
Module Nga1 : UTG. Include Oua. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Nga1.
Module Nga2 : UTG. Module Sub := Oua.Sub. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Nga2.
Module Nga3 : UTG. Module Sub := IdS Oua.Sub. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Nga3.
Module Nga4 : UTG.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G (X : FT) : GT. Module C := Sub.FF X. End G.
End Nga4.
Module Rga1 := Nga1.G Z.
Module Rga2 := Nga2.G Z.
Module Rga3 := Nga3.G Z.
Module Rga4 := Nga4.G Z.
Module Type UTR. Declare Module Sub : USUB. Module R := Sub.FF Z. End UTR.
Module Nra1 : UTR. Include Oua. Module R := Sub.FF Z. End Nra1.
Module Nra2 : UTR. Module Sub := Oua.Sub. Module R := Sub.FF Z. End Nra2.
Module Nra3 : UTR. Module Sub := IdS Oua.Sub. Module R := Sub.FF Z. End Nra3.
Module Nra4 : UTR.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
End Nra4.
Module Type UTD. Declare Module Sub : USUB. Declare Module R : ST. End UTD.
Module Nda1 : UTD. Include Oua. Module R := Sub.FF Z. End Nda1.
Module Nda2 : UTD. Module Sub := Oua.Sub. Module R := Sub.FF Z. End Nda2.
Module Nda3 : UTD. Module Sub := IdS Oua.Sub. Module R := Sub.FF Z. End Nda3.
Module Nda4 : UTD.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
End Nda4.
Module Oda1 := Nda1.
Module Oda2 := Nda2.
Module Oda3 := Nda3.
Module Oda4 := Nda4.
Module Type UTC. Declare Module Sub : USUB. Parameter c : nat. End UTC.
Module Npa : UTC.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Npa.
Module Npp : UTC.
  Module Sub. Module FF (X : FT) : ST. Parameter q : nat. End FF. End Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Npp.

Definition f423 : nat := RHa1.R.q.
Definition f424 : nat := RHa2.R.q.
Definition f425 : nat := RHa3.R.q.
Definition f426 : nat := RHa4.R.q.
Definition f427 : nat := Rga1.C.q.
Definition f428 : nat := Rga2.C.q.
Definition f429 : nat := Rga3.C.q.
Definition f430 : nat := Rga4.C.q.
Definition f431 : nat := Nra1.R.q.
Definition f432 : nat := Nra2.R.q.
Definition f433 : nat := Nra3.R.q.
Definition f434 : nat := Nra4.R.q.
Definition f435 : nat := Oda1.R.q.
Definition f436 : nat := Oda2.R.q.
Definition f437 : nat := Oda3.R.q.
Definition f438 : nat := Oda4.R.q.
Definition f439 : nat := Npa.c.
Definition f440 : nat := Npp.c.
Print Assumptions f423.
Print Assumptions f424.
Print Assumptions f425.
Print Assumptions f426.
Print Assumptions f427.
Print Assumptions f428.
Print Assumptions f429.
Print Assumptions f430.
Print Assumptions f431.
Print Assumptions f432.
Print Assumptions f433.
Print Assumptions f434.
Print Assumptions f435.
Print Assumptions f436.
Print Assumptions f437.
Print Assumptions f438.
Print Assumptions f439.
Print Assumptions f440.
