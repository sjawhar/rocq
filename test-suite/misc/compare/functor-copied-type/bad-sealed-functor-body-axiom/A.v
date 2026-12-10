(* thma through Rha.q, where Rha := Ha Z and the sealed Ha (X : FT) : ST
   holds, in its body, C := Nii.FF X, an application of the copied functor
   Nii.FF, whose hidden implementation in Oii defines q from the axiom a, and
   q := C.q. The report names both Rha.C.q, the field ST leaves without a body
   in the copy's type, and Rha.C.a, the axiom the hidden implementation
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
Module Ha (X : FT) : ST. Module C := Nii.FF X. Definition q := C.q. End Ha.
Module Rha := Ha Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rha.q. reflexivity. Qed.
