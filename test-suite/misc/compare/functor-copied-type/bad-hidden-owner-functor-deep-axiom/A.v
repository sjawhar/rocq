(* thma through Rha.q, where Rha := Ha Z and the sealed functor Ha (X : FT)
   : ST hides the sealed module Hid : HT hiding Hid2 : UT
   (bad-hidden-owner-functor-deep says why N.FF is a copy of a sealed
   module's type), and Hid2's hidden Sub.FF defines q from the axiom a. The
   report names both Rha.Hid.R.q, the field ST leaves without a body, and
   Rha.Hid.R.a, the axiom the hidden implementation reaches; the config
   permits neither. *)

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
Module Ha (X : FT) : ST.
  Module Hid : HT.
    Module Hid2 : UT.
      Module Sub. Module FF (X0 : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
    End Hid2.
    Module N := Hid2.Sub.
    Module R := N.FF X.
  End Hid.
  Definition q := Hid.R.q.
End Ha.
Module Rha := Ha Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rha.q. reflexivity. Qed.
