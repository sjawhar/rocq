(* Rows F539 to F548 of misc/statement_report_functor.sh, library
   T.OwnNestAx: the shapes of OwnNest.v whose FF defines q from the axiom a
   (Oua, or a hidden sibling with that body), in the same order. A copy
   (F539 to F542, F544 to F547) names the axiom a and the field q; Print
   Assumptions names a alone (pinned). The unsealed controls (F543, F548)
   name a alone, as Print Assumptions does. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module IdS (X : USUB) := X.
Module Oua. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oua.
Module Type GT. Declare Module C : ST. End GT.
Module Type STK. Declare Module KK : GT. End STK.
Module Type UTG2. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. End UTG2.
Module Type UTG4. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. Declare Module G4 (X : USUB) : STK. End UTG4.
Module Ngba1 : UTG2.
  Include Oua.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngba1.
Module RGba1 := Ngba1.G2 Ngba1.Sub.
Module Ngba2 : UTG2.
  Module Sub := Oua.Sub.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngba2.
Module RGba2 := Ngba2.G2 Ngba2.Sub.
Module Ngba3 : UTG2.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngba3.
Module RGba3 := Ngba3.G2 Ngba3.Sub.
Module Ngba4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngba4.
Module RGba4 := Ngba4.G2 Ngba4.Sub.
Module Ngbau.
  Include Oua.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngbau.
Module RGbau := Ngbau.G2 Ngbau.Sub.
Module Ng4a1 : UTG4.
  Include Oua.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng4a1.
Module R4a1 := Ng4a1.G4 Ng4a1.Sub.
Module Ng4a2 : UTG4.
  Module Sub := Oua.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng4a2.
Module R4a2 := Ng4a2.G4 Ng4a2.Sub.
Module Ng4a3 : UTG4.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng4a3.
Module R4a3 := Ng4a3.G4 Ng4a3.Sub.
Module Ng4a4 : UTG4.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng4a4.
Module R4a4 := Ng4a4.G4 Ng4a4.Sub.
Module Ng4au.
  Include Oua.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng4au.
Module R4au := Ng4au.G4 Ng4au.Sub.

Definition f539 : nat := RGba1.C.q.
Definition f540 : nat := RGba2.C.q.
Definition f541 : nat := RGba3.C.q.
Definition f542 : nat := RGba4.C.q.
Definition f543 : nat := RGbau.C.q.
Definition f544 : nat := R4a1.KK.C.q.
Definition f545 : nat := R4a2.KK.C.q.
Definition f546 : nat := R4a3.KK.C.q.
Definition f547 : nat := R4a4.KK.C.q.
Definition f548 : nat := R4au.KK.C.q.
Print Assumptions f539.
Print Assumptions f540.
Print Assumptions f541.
Print Assumptions f542.
Print Assumptions f543.
Print Assumptions f544.
Print Assumptions f545.
Print Assumptions f546.
Print Assumptions f547.
Print Assumptions f548.
