(* thma through Nax.c, where the sealed Nax : UTC writes Module Sub := IdSx
   Oux.Sub and defines c := R.q with R := Sub.FF Z inside its implementation.
   The walk reads Sub in Nax's type, also for an application written inside
   its implementation, a limit that fails closed, though the kernel typed it
   against the implementation's Sub, so the functor that the application
   applies is a copy of USUB's FF, held only by that type. The report names
   Nax.R.a and Nax.R.q, which the config does not permit. *)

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
Module Type UTC. Declare Module Sub : USUB. Parameter c : nat. End UTC.
Module Oux. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oux.
Module IdSx (X : USUB) := X.
Module Nax : UTC.
  Module Sub := IdSx Oux.Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Nax.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Nax.c. reflexivity. Qed.
