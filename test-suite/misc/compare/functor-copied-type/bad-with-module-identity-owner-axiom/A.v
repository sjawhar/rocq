(* thma through A0a.q, A0a := Na.FF Z, with Na reached through Owai := IdUw
   Owa, an identity application of the sealed Owa : (UT with Module Sub :=
   Ouwa.Sub) := Ouwa. Owa's own Sub is Ouwa.Sub, the target of the with
   Module link, so the walk follows that link on this route as on Owa.Sub
   itself, and reads Ouwa's FF, whose body defines q from the axiom a and is
   sealed by ST: no copy. The report names A0a.a alone, which the config does
   not permit. *)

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
Module Ouwa.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Ouwa.
Module Owa : (UT with Module Sub := Ouwa.Sub) := Ouwa.
Module IdUw (X : UT) := X.
Module Owai := IdUw Owa.
Module Na := Owai.Sub.
Module A0a := Na.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists A0a.q. reflexivity. Qed.
