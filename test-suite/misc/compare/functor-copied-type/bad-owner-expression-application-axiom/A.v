(* thma through Rex.q, Rex := Oex.Sub.FF Z, where the sealed Oex : UT is
   implemented by an expression that reaches Oux, which is not sealed and
   writes Module Sub := Hid with a sibling Hid; Oex is the identity
   application IdOx Oux of a functor over UT0x, a second name of UT. UT alone
   holds Sub, so FF is a copy of a sealed module's type whatever Oux gives
   for Sub: the walk reads Oux as the implementation of a sealed owner, which
   the seal marks ([seal] in checker/mod_impl.ml). The report names Rex.q,
   the field ST leaves without a body, and Rex.a, the axiom FF's body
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
Module Oux. Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid. Module Sub := Hid. End Oux.
Module Type UT0x. Declare Module Sub : USUB. End UT0x.
Module IdOx (X : UT0x) := X.
Module Oex : UT := IdOx Oux.
Module Rex := Oex.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rex.q. reflexivity. Qed.
