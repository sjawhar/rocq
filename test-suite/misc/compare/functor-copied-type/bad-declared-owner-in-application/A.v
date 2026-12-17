(* thmc through R.q, R := Rf.O.Sub.FF Z, where Rf := GO Z is an application
   that is not ascribed, of a functor whose result type RTO declares O : UT
   and whose body seals O by UT. Below Rf the walk reads GO's body, where O
   is a sealed owner, so Sub is a submodule of its type and Sub.FF is a copy
   of a sealed module's type, whatever RTO's Declare Module says: the report
   names R.q, the field ST leaves without a body, which the config does not
   permit, beside what the hidden FF reaches (q := 0). *)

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
Module Type RTO. Declare Module O : UT. End RTO.
Module GO (Y : FT) : RTO.
  Module O : UT.
    Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  End O.
End GO.
Module Rf := GO Z.
Module R := Rf.O.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists R.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
