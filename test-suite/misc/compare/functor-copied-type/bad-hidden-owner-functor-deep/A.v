(* thmc through Rh.q, where Rh := H Z and the sealed functor H (X : FT) : ST
   hides the sealed module Hid : HT, which in turn hides the copy's owner
   Hid2 : UT, with N := Hid2.Sub, R := N.FF X inside Hid and q := Hid.R.q
   in H. Inside Hid's implementation Hid2 is sealed by UT and Hid2.Sub is
   declared only by USUB, so N.FF is a copy of a sealed module's type: the
   report names Rh.Hid.R.q, the field ST leaves without a body, which the
   config does not permit, beside what Hid2's hidden Sub.FF reaches
   (q := 0). *)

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
Module H (X : FT) : ST.
  Module Hid : HT.
    Module Hid2 : UT.
      Module Sub. Module FF (X0 : FT) : ST. Definition q := 0. End FF. End Sub.
    End Hid2.
    Module N := Hid2.Sub.
    Module R := N.FF X.
  End Hid.
  Definition q := Hid.R.q.
End H.
Module Rh := H Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rh.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
