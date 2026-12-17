(* thma through Xi.R.q, where the functor Hx (Y : FT) declares the sealed
   Na : UTD, which writes Module Sub := IdSx Oux.Sub and writes R := Sub.FF
   Y, read through Rx := Hx Z and the identity application Xi := IdD Rx.Na.
   The walk reads Sub in Rx.Na's type, also for an application written inside
   its implementation, a limit that fails closed, though the kernel typed it
   against the implementation's Sub, so the functor that the application
   applies is a copy of USUB's FF, held only by that type. The report names
   Rx.Na.R.a and Rx.Na.R.q, which the config does not permit. *)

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
Module Hx (Y : FT).
  Module Na : UTD. Module Sub := IdSx Oux.Sub. Module R := Sub.FF Y. End Na.
End Hx.
Module Rx := Hx Z.
Module Xa := Rx.Na.
Module Xi := IdD Rx.Na.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Xi.R.q. reflexivity. Qed.
