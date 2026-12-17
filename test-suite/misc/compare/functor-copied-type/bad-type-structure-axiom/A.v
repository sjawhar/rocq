(* thma through Rsa.q, where Rsa := Nsa.FF Z, Nsa := Osa.Sub, and the type
   UTS of the sealed Osa writes Sub as a structure (bad-type-structure says
   why Nsa.FF is a copy of a sealed module's type), and Osa's hidden Sub.FF
   defines q from the axiom a. The report names both Rsa.q, the field ST
   leaves without a body, and Rsa.a, the axiom the hidden implementation
   reaches; the config permits neither. *)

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
Module Type UTS. Module Sub. Declare Module FF (X : FT) : ST. End Sub. End UTS.
Module Osa : UTS.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Osa.
Module Nsa := Osa.Sub.
Module Rsa := Nsa.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rsa.q. reflexivity. Qed.
