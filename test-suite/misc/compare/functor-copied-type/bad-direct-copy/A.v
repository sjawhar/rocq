(* thmc through Ad.q, where Ad := Oi.Sub.FF Z applies the copied functor
   Oi.Sub.FF directly, with no copy module between. Oi.Sub.FF is the functor
   the type USUB writes under Oi.Sub, which the sealed Oi declares only by its
   type UT, so the report names Ad.q as an assumption, which the config does
   not permit, beside what Oi's hidden Sub.FF reaches. A walk that decides the
   copied type only where a copy module stands between reads Oi's hidden
   Sub.FF for Ad and names nothing. *)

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
Module Ad := Oi.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Ad.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
