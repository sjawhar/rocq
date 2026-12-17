(* thma through Rx.q, with Ax := IdTx Nax.Sub, an identity application of the
   owner's Sub, and Rx := Ax.FF Z, where the sealed Nax : UT writes Module
   Sub := IdSx Oux.Sub, an identity application. UT alone holds Sub, so FF is
   a copy of a sealed module's type on every route to it. The report names
   Rx.q, the field ST leaves without a body, and Rx.a, the axiom FF's body
   reaches, which the config does not permit. *)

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
Module Oux. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oux.
Module IdSx (X : USUB) := X.
Module Nax : UT.
  Module Sub := IdSx Oux.Sub.
End Nax.
Module IdTx (X : USUB) := X.
Module Ax := IdTx Nax.Sub.
Module Rx := Ax.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rx.q. reflexivity. Qed.
