(* thmc through Rp.q, where Rp := H Ni and H (S : USUB) := S.FF Z applies
   its parameter's functor: bound to the copy Ni := Oi.Sub, S.FF is Ni.FF,
   the abstract functor USUB writes, so the report names Rp.q as an
   assumption, which the config does not permit, beside what Oi's hidden
   Sub.FF reaches. A walk that decides the copied type only at the functor
   path it is written with reads Oi's hidden Sub.FF for Rp and names
   nothing. *)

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
Module H (S : USUB) := S.FF Z.
Module Rp := H Ni.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rp.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
