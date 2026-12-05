(* thmc through Oh.R.q, where the sealed Oh : HT hides the copy's owner
   Hid : UT, with N := Hid.Sub and R := N.FF Z inside Oh's body. Because HT
   hides Hid, the environment holds nothing at Oh.Hid.Sub.FF, while inside
   Oh's implementation Hid is sealed by UT and Hid.Sub is declared only by
   USUB: N.FF is a copy of a sealed module's type, so the report names
   Oh.R.q, the field ST leaves without a body, which the config does not
   permit, beside what Hid's hidden Sub.FF reaches (q := 0). *)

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
Module Type HT. Declare Module R : ST. End HT.
Module Oh : HT.
  Module Hid : UT.
    Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module R := N.FF Z.
End Oh.

Theorem thmc : exists n : nat, n = n.
Proof. exists Oh.R.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
