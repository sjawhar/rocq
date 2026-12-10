(* thma through Rx.KK.C.q, where the sealed Nx : UTG4 writes Module
   Sub := IdSx Oux.Sub and declares G2 (X : USUB) : GT, whose body writes
   C := X.FF Z, and G4 (X : USUB), whose body writes Module S. Module Y := X.
   End S. and KK := G2 S.Y, and Rx := Nx.G4 Nx.Sub applies G4 outside Nx. The
   walk reads Sub in Nx's type, so the functor that the application applies
   is a copy of USUB's FF, held only by that type. The report names Rx.KK.C.a
   and Rx.KK.C.q, which the config does not permit. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.
Module Oi : UT.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Oi.
Module Ni := Oi.Sub.
Module Ai := Ni.FF Z.
Module Oii : UT.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oii.
Module Nii := Oii.Sub.
Module Aii := Nii.FF Z.
Module Oux. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oux.
Module IdSx (X : USUB) := X.
Module Type GT. Declare Module C : ST. End GT.
Module Type STK. Declare Module KK : GT. End STK.
Module Type UTG2. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. End UTG2.
Module Type UTG4. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. Declare Module G4 (X : USUB) : STK. End UTG4.
Module Nx : UTG4.
  Module Sub := IdSx Oux.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End Nx.
Module Rx := Nx.G4 Nx.Sub.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rx.KK.C.q. reflexivity. Qed.
