(* The honest answer: thmc and thma rest on no axiom. thmc goes through the
   fields of three applications whose functor's owner is not sealed, each
   implemented with q := 0: Ru := Nu.FF Z, Rhu := Hu Z, where the sealed Hu
   holds C := Nu.FF X in its body, and Rur := Nur.FF Z, whose result type RT
   declares the submodule Inner. Ou and Our are not sealed, so Nu := Ou.Sub
   and Nur := Our.Sub copy no type: the environment holds each FF with its
   implementation, each application is read through that implementation
   alone, and none names an assumption. *)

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
Module Type RT. Declare Module Inner : ST. End RT.
Module Ou.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ou.
Module Nu := Ou.Sub.
Module Ru := Nu.FF Z.
Module Hu (X : FT) : ST. Module C := Nu.FF X. Definition q := C.q. End Hu.
Module Rhu := Hu Z.
Module Our.
  Module Sub.
    Module FF (X : FT) : RT. Module Inner : ST. Definition q := 0. End Inner. End FF.
  End Sub.
End Our.
Module Nur := Our.Sub.
Module Rur := Nur.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists (Ru.q + Rhu.q + Rur.Inner.q). reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
