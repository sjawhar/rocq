(* thmc through Rec.q, Rec := Oec.Sub.FF Z, where the sealed Oec : UT is
   implemented by an expression that reaches Ouc, which is not sealed and
   writes Module Sub := Hid with a sibling Hid; Oec is the identity
   application IdOc Ouc of a functor over UT0c, a second name of UT. UT alone
   holds Sub, so FF is a copy of a sealed module's type whatever Ouc gives
   for Sub: the walk reads Ouc as the implementation of a sealed owner, which
   the seal marks ([seal] in checker/mod_impl.ml). The report names Rec.q,
   the field ST leaves without a body, which the config does not permit. *)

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
Module Ouc. Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid. Module Sub := Hid. End Ouc.
Module Type UT0c. Declare Module Sub : USUB. End UT0c.
Module IdOc (X : UT0c) := X.
Module Oec : UT := IdOc Ouc.
Module Rec := Oec.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rec.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
