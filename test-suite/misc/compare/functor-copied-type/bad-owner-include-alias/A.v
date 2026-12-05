(* thmc through Rc.q, Rc := Nc.FF Z with Nc := Nac.Sub, where the sealed Nac
   : UT includes Ouc, which is not sealed. UT alone holds Sub, so FF is a
   copy of a sealed module's type whatever the implementation gives for Sub.
   The report names Rc.q, the field ST leaves without a body, which the
   config does not permit. *)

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
Module Ouc. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ouc.
Module Nac : UT. Include Ouc. End Nac.
Module Nc := Nac.Sub.
Module Rc := Nc.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rc.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
