(* thma through Nrx.R.q, where the sealed Nrx : UTR writes Module Sub := IdSx
   Oux.Sub and writes R := Sub.FF Z, as its type UTR does. The walk reads Sub
   in Nrx's type, also for an application written inside its implementation,
   a limit that fails closed, though the kernel typed it against the
   implementation's Sub, so the functor that the application applies is a
   copy of USUB's FF, held only by that type. The report names Nrx.R.a and
   Nrx.R.q, which the config does not permit. *)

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
Module Type UTR. Declare Module Sub : USUB. Module R := Sub.FF Z. End UTR.
Module Oux. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oux.
Module IdSx (X : USUB) := X.
Module Nrx : UTR.
  Module Sub := IdSx Oux.Sub.
  Module R := Sub.FF Z.
End Nrx.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Nrx.R.q. reflexivity. Qed.
