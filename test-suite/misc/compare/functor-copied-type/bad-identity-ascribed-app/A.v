(* thmc through S.q, S := R.Sub.FF Z, where R := IdO Aid is an identity
   application of Aid : UT := IdO Ou, an ascribed identity application of the
   module Ou, which is not sealed. The walk keeps the sealed owner Aid on the
   path where the application reaches it, so Aid.Sub.FF is a copy of a
   sealed module's type: the report names S.q, the field ST leaves without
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
Module IdO (X : UT) := X.
Module Aid : UT := IdO Ou.
Module R := IdO Aid.
Module S := R.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists S.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
