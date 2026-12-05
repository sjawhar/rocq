(* thmc through A0.q, A0 := C1.FF Z, C1 := I1 N an identity application, N := Oc.Sub and Oc := Include Oi copies the sealed owner Oi by including it. *)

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
Module Oc. Include Oi. End Oc.
Module N := Oc.Sub.
Module I1 (X : USUB) := X.
Module C1 := I1 N.
Module A0 := C1.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists A0.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
