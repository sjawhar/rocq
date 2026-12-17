(* thma through Rha.q, where Rha := Ha Z and the sealed functor Ha (X : FT)
   : ST hides the copy's owner Hid : UT (bad-hidden-owner-functor says why
   N.FF is a copy of a sealed module's type), and Hid's hidden Sub.FF
   defines q from the axiom a. The report names both Rha.C.q, the field ST
   leaves without a body, and Rha.C.a, the axiom the hidden implementation
   reaches; the config permits neither. *)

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
Module Ha (X : FT) : ST.
  Module Hid : UT.
    Module Sub. Module FF (X0 : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module C := N.FF X.
  Definition q := C.q.
End Ha.
Module Rha := Ha Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rha.q. reflexivity. Qed.
