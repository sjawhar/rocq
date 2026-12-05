(* thmc through Rg.q, where Rg := G Z and Module G (X : FT) := Ni.FF X is a
   functor an expression defines over the copied functor. The walk follows G
   to Ni.FF, the abstract functor USUB writes, so the report names Rg.q as an
   assumption, which the config does not permit. *)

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
Module G (X : FT) := Ni.FF X.
Module Rg := G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rg.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
