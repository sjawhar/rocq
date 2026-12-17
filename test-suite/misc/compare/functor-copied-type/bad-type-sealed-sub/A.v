(* thmc through Rd.q, where Rd := Nd.FF Z, Nd := Od.Sub, and the type UTD of
   the sealed Od writes Sub as a sealed structure, Module Sub : USUB. ...
   End Sub., whose own FF has a body. The environment holds Od.Sub as UTD
   writes it, under the sealed Od, and Od.Sub.FF as USUB declares it, with
   no body, so Nd.FF is a copy of a sealed module's type, as Ni.FF is: the
   report names Rd.q, the field ST leaves without a body, which the config
   does not permit, beside what Od's hidden Sub.FF reaches (q := 0). *)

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
Module Nd := Od.Sub.
Module Rd := Nd.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rd.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
