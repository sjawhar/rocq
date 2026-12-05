(* thma through Rhx.R.q, where Rhx := Nhx.H Z applies, outside the sealed
   Nhx : UTH, the functor H that Nhx declares, whose body writes R := Sub.FF
   Y, and Nhx writes Module Sub := IdSx Oux.Sub. The walk reads Sub in Nhx's
   type, also for an application written inside its implementation, a limit
   that fails closed, though the kernel typed it against the implementation's
   Sub, so the functor that the application applies is a copy of USUB's FF,
   held only by that type. The report names Rhx.R.a and Rhx.R.q, which the
   config does not permit. *)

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
Module Type STR. Declare Module R : ST. End STR.
Module Type UTH. Declare Module Sub : USUB. Declare Module H (Y : FT) : STR. End UTH.
Module Oux. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oux.
Module IdSx (X : USUB) := X.
Module Nhx : UTH.
  Module Sub := IdSx Oux.Sub.
  Module H (Y : FT). Module R := Sub.FF Y. End H.
End Nhx.
Module Rhx := Nhx.H Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rhx.R.q. reflexivity. Qed.
