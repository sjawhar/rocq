(* thmc through Rd.q, where Rd := Nd.FF Z and Nd := Id Ni is an identity
   application of the copy Ni := Oi.Sub. Nd.FF is the abstract functor USUB
   writes, as Ni.FF is, so the report names Rd.q as an assumption, which the
   config does not permit, beside what Oi's hidden Sub.FF reaches. A walk
   that decides the copied type only at an alias reads Oi's hidden Sub.FF for
   Rd and names nothing. *)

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
Module Id (X : USUB) := X.
Module Nd := Id Ni.
Module Rd := Nd.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rd.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
