(* thmc through Rdd.q, where Rdd := Od.Sub.FF Z applies the copied functor
   directly, with no copy module between, and the type UTD of the sealed Od
   writes Sub as a sealed structure (bad-type-sealed-sub says why Od.Sub.FF
   is a copy of a sealed module's type). The report names Rdd.q, which the
   config does not permit, beside what Od's hidden Sub.FF reaches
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
Module Type UTD.
  Module Sub : USUB. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
End UTD.
Module Od : UTD.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Od.
Module Rdd := Od.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rdd.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
