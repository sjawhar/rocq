(* thma through Sa.q, Sa := Ra.Sub.FF Z, with Ra := IdO Aida an identity
   application of an ascribed identity application of a module that is not
   sealed (bad-identity-ascribed-app says why Aida.Sub.FF is a copy of a
   sealed module's type), and Oua's FF defines q from the axiom a. The
   report names both Sa.q, the field ST leaves without a body, and Sa.a, the
   axiom the implementation reaches; the config permits neither. *)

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
Module Oua.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oua.
Module IdO (X : UT) := X.
Module Aida : UT := IdO Oua.
Module Ra := IdO Aida.
Module Sa := Ra.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sa.q. reflexivity. Qed.
