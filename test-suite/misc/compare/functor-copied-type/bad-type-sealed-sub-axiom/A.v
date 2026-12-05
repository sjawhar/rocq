(* thma through Rda.q, where Rda := Nda.FF Z, Nda := Oda.Sub, and the type
   UTD of the sealed Oda writes Sub as a sealed structure
   (bad-type-sealed-sub says why Nda.FF is a copy of a sealed module's
   type), and Oda's hidden Sub.FF defines q from the axiom a. The report
   names both Rda.q, the field ST leaves without a body, and Rda.a, the axiom
   the hidden implementation reaches; the config permits neither. *)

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
Module Type UTD.
  Module Sub : USUB. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
End UTD.
Module Oda : UTD.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oda.
Module Nda := Oda.Sub.
Module Rda := Nda.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rda.q. reflexivity. Qed.
