(* thmc through Rh.q, where Rh := H Z and the sealed H (X : FT) : ST holds,
   in its body, C := Ni.FF X, an application of the copied functor Ni.FF, and
   q := C.q. ST hides C, so the copy's application Rh.C is reached only
   through H's hidden body: the report names Rh.C.q, the field ST leaves
   without a body in the copy's type, which the config does not permit,
   beside what Oi's hidden Sub.FF reaches (q := 0). *)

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
Module H (X : FT) : ST. Module C := Ni.FF X. Definition q := C.q. End H.
Module Rh := H Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rh.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
