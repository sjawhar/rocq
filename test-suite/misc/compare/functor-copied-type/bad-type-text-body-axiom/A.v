(* thma through Rba.q, Rba := Oba.Sub.FF Z, where the type UTB1 of the
   sealed Oba defines Sub.FF with a body that FF's own result type ST seals
   (bad-type-text-body says why Oba.Sub.FF is a copy of a sealed module's
   type), and Oba's hidden FF defines q from the axiom a. The report names
   both Rba.q, the field ST leaves without a body, and Rba.a, the axiom the
   hidden implementation reaches; the config permits neither. *)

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
Module Type UTB1.
  Module Sub. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
End UTB1.
Module Oba : UTB1.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oba.
Module Rba := Oba.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rba.q. reflexivity. Qed.
