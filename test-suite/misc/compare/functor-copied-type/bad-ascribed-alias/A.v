(* thmc through R.q, R := Na2.Sub.FF Z, where Na2 : UT := Ou ascribes the
   type UT to an alias of the module Ou, which is not sealed. Na2 is
   ascribed the type UT, so it is a sealed owner, though the environment
   records Ou as its implementation, and Na2.Sub is a submodule of its type: Na2.Sub.FF is a copy of a sealed
   module's type, though the walk reaches its declaration as Ou.Sub.FF, and
   keeps Na2 on the path. The report names R.q, the field ST leaves without
   a body, which the config does not permit, beside what Ou's FF reaches
   (q := 0). *)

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
Module Ou.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ou.
Module Na2 : UT := Ou.
Module R := Na2.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists R.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
