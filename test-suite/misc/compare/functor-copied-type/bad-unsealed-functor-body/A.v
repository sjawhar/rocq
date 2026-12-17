(* thmc through Rhu.q, where Rhu := Hu Z and the functor Hu (X : FT), which
   no type seals, holds, in its body, C := Ni.FF X, an application of the
   copied functor Ni.FF, and q := C.q. Rhu.q is C.q, the copy's field Rhu.C.q,
   which ST leaves without a body: the report names it, which the config does
   not permit, beside what Oi's hidden Sub.FF reaches (q := 0). *)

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
Module Hu (X : FT). Module C := Ni.FF X. Definition q := C.q. End Hu.
Module Rhu := Hu Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rhu.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
