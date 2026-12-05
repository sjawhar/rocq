(* thma through Rxa.q, Rxa := Oxa.Sub.FF Z, the route of
   bad-text-alias-owner, where Oxa's FF defines q from the axiom a. The
   report names both Rxa.q, the field ST leaves without a body, and Rxa.a,
   the axiom the implementation reaches; the config permits neither. *)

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
Module Oxa : UTX.
  Module Sub. Module FF (Y : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oxa.
Module Rxa := Oxa.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rxa.q. reflexivity. Qed.
