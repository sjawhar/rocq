(* thmc through S.q, S := N.FF Z, where N := O.Sub and O : UT is sealed: the
   environment holds O.Sub.FF only as UT's text, so it is a copy of a sealed
   module's type, though O's hidden Sub gives it as Module FF := F0, an
   alias of a functor with a body. The walk reaches F0's body only through
   that copy, so the copy decides there too. The report names S.q, the field
   ST leaves without a body, which the config does not permit, beside what
   F0 reaches (q := 0). *)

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
Module F0 (X : FT) : ST. Definition q := 0. End F0.
Module O : UT. Module Sub. Module FF := F0. End Sub. End O.
Module N := O.Sub.
Module S := N.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists S.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
