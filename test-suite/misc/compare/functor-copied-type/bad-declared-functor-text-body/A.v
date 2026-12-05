(* thmc through Sdd.q, Sdd := Rdd.G Z, where Rdd := Dd.FF Z applies the
   functor FF of the declared module Dd, which has no body. FF's result type
   RTD defines G with the body q := 1 under G's own result type ST. Rdd is
   held only by a type, so G's entry comes from RTD's text, which ST seals:
   Sdd.q has no body in the environment, and Rdd.G is a copy of a type. The
   report names Sdd.q, the field ST leaves without a body, which the config
   does not permit. *)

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
Module Type RTD. Module G (Y : FT) : ST. Definition q := 1. End G. End RTD.
Module Type USD. Declare Module FF (X : FT) : RTD. End USD.
Declare Module Dd : USD.
Module Rdd := Dd.FF Z.
Module Sdd := Rdd.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Sdd.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
