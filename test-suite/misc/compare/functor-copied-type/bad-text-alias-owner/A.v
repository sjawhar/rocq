(* thmc through Rx.q, Rx := Ox.Sub.FF Z, where the sealed Ox : UTX
   implements Sub as a structure of its own, and UTX writes Sub as the plain
   alias Module Sub := Xm. The kernel compares Ox's Sub with that alias by
   module type alone, so it ties Ox's FF to nothing UTX names, and FF is a
   copy of a sealed module's type. The report names Rx.q, the field ST
   leaves without a body, which the config does not permit, beside what
   Ox's FF reaches (q := 0). *)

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
Module Xm. Module FF (Y : FT) : ST. Definition q := 1. End FF. End Xm.
Module Type UTX. Module Sub := Xm. End UTX.
Module Ox : UTX.
  Module Sub. Module FF (Y : FT) : ST. Definition q := 0. End FF. End Sub.
End Ox.
Module Rx := Ox.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rx.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
