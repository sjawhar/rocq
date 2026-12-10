(* Rows F529 to F538 of misc/statement_report_functor.sh, library T.OwnNest:
   a functor that a sealed owner declares, applied outside the owner to the
   owner's own Sub, whose body reaches its parameter through an alias in a
   submodule, Module S. Module Y := X. End S. (mod_impl.mli states the rule
   at Functor_body's copy). Each form gives Sub by an Include, an alias, an
   identity application or a hidden sibling of the unsealed Ou (1 to 4).
   The walk reads Sub in the owner's type, so each is a copy.
   - F529 to F532 (a copy): Ngb<n> : UTG2 declares G2 (X : USUB) : GT, whose
     body writes C := S.Y.FF Z, and RGb<n> := Ngb<n>.G2 Ngb<n>.Sub: RGb<n>.C
     names the field RGb<n>.C.q that ST leaves without a body; Print
     Assumptions is closed (pinned). F533 (not a copy): the unsealed Ngbu.
   - F534 to F537 (a copy): Ng4<n> : UTG4 declares G2, whose body writes
     C := X.FF Z, and G4 (X : USUB), whose body writes KK := G2 S.Y, and
     R4<n> := Ng4<n>.G4 Ng4<n>.Sub: R4<n>.KK.C names R4<n>.KK.C.q; Print
     Assumptions is closed (pinned). F538 (not a copy): the unsealed Ng4u. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module IdS (X : USUB) := X.
Module Ou. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou.
Module Type GT. Declare Module C : ST. End GT.
Module Type STK. Declare Module KK : GT. End STK.
Module Type UTG2. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. End UTG2.
Module Type UTG4. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. Declare Module G4 (X : USUB) : STK. End UTG4.
Module Ngb1 : UTG2.
  Include Ou.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngb1.
Module RGb1 := Ngb1.G2 Ngb1.Sub.
Module Ngb2 : UTG2.
  Module Sub := Ou.Sub.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngb2.
Module RGb2 := Ngb2.G2 Ngb2.Sub.
Module Ngb3 : UTG2.
  Module Sub := IdS Ou.Sub.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngb3.
Module RGb3 := Ngb3.G2 Ngb3.Sub.
Module Ngb4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngb4.
Module RGb4 := Ngb4.G2 Ngb4.Sub.
Module Ngbu.
  Include Ou.
  Module G2 (X : USUB) : GT. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Ngbu.
Module RGbu := Ngbu.G2 Ngbu.Sub.
Module Ng41 : UTG4.
  Include Ou.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng41.
Module R41 := Ng41.G4 Ng41.Sub.
Module Ng42 : UTG4.
  Module Sub := Ou.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng42.
Module R42 := Ng42.G4 Ng42.Sub.
Module Ng43 : UTG4.
  Module Sub := IdS Ou.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng43.
Module R43 := Ng43.G4 Ng43.Sub.
Module Ng44 : UTG4.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng44.
Module R44 := Ng44.G4 Ng44.Sub.
Module Ng4u.
  Include Ou.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Ng4u.
Module R4u := Ng4u.G4 Ng4u.Sub.

Definition f529 : nat := RGb1.C.q.
Definition f530 : nat := RGb2.C.q.
Definition f531 : nat := RGb3.C.q.
Definition f532 : nat := RGb4.C.q.
Definition f533 : nat := RGbu.C.q.
Definition f534 : nat := R41.KK.C.q.
Definition f535 : nat := R42.KK.C.q.
Definition f536 : nat := R43.KK.C.q.
Definition f537 : nat := R44.KK.C.q.
Definition f538 : nat := R4u.KK.C.q.
Print Assumptions f529.
Print Assumptions f530.
Print Assumptions f531.
Print Assumptions f532.
Print Assumptions f533.
Print Assumptions f534.
Print Assumptions f535.
Print Assumptions f536.
Print Assumptions f537.
Print Assumptions f538.
