(* thma through Rx.C.q, where the sealed Nx : UTG2 writes Module Sub := IdSx
   Oux.Sub and declares G2 (X : USUB) : GT, whose body writes Y := IdSx X and
   C := Y.FF Z, and Rx := Nx.G2 Nx.Sub applies it outside Nx. The walk reads
   Sub in Nx's type, so the functor that the application applies is a copy of
   USUB's FF, held only by that type. The report names Rx.C.a and Rx.C.q,
   which the config does not permit. *)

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
Module Type STR. Declare Module R : ST. End STR.
Module Type GT. Declare Module C : ST. End GT.
Module Type UTG2. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. End UTG2.
Module Type UTH2. Declare Module Sub : USUB. Declare Module H (Y : USUB) : STR. End UTH2.
Module Type UTG2C. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. Declare Module Rgi : GT. End UTG2C.
Module Type UTD. Declare Module Sub : USUB. Declare Module R : ST. End UTD.
Module Type UTG. Declare Module Sub : USUB. Declare Module G (X : FT) : GT. End UTG.
Module IdD (X : UTD) := X.
Module Nx : UTG2.
  Module Sub := IdSx Oux.Sub.
  Module G2 (X : USUB) : GT. Module Y := IdSx X. Module C := Y.FF Z. End G2.
End Nx.
Module Rx := Nx.G2 Nx.Sub.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rx.C.q. reflexivity. Qed.
