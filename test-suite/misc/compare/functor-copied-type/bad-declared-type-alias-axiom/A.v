(* thma through Sa.q, Sa := Dea.E.Sub.FF Z, with the declared Dea : DTEa,
   whose type writes E : UT := Oua (bad-declared-type-alias says why
   Dea.E.Sub.FF is a copy of a sealed module's type), and Oua's FF defines q
   from the axiom a. The report names both Sa.q, the field ST leaves without
   a body, and Sa.a, the axiom the implementation reaches; the config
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
Module Oua.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oua.
Module Type DTEa. Module E : UT := Oua. End DTEa.
Declare Module Dea : DTEa.
Module Sa := Dea.E.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sa.q. reflexivity. Qed.
