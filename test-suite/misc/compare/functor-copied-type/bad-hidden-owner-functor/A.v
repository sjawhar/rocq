(* thmc through Rh.q, where Rh := H Z and the sealed functor H (X : FT) : ST
   hides the copy's owner Hid : UT, with N := Hid.Sub, C := N.FF X and
   q := C.q inside H's body. The environment holds nothing at
   Rh.Hid.Sub.FF, while inside Rh's read body Hid is sealed by UT and
   Hid.Sub is declared only by USUB: N.FF is a copy of a sealed module's
   type, so the report names Rh.C.q, the field ST leaves without a body,
   which the config does not permit, beside what Hid's hidden Sub.FF
   reaches (q := 0). *)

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
Module H (X : FT) : ST.
  Module Hid : UT.
    Module Sub. Module FF (X0 : FT) : ST. Definition q := 0. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module C := N.FF X.
  Definition q := C.q.
End H.
Module Rh := H Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rh.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
