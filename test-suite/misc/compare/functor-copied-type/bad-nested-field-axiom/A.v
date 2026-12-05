(* thma through Rna.Inner.q, where Rna := Nna.FF Z and Nna := Ona.Sub, as in
   bad-nested-field, and Ona's hidden Sub.FF defines Inner.q from the axiom a.
   The report names both Rna.Inner.q, the field RT leaves without a body, and
   Rna.Inner.a, the axiom the hidden implementation reaches; the config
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
Module Type RT. Declare Module Inner : ST. End RT.
Module Type USUBR. Declare Module FF (X : FT) : RT. End USUBR.
Module Type UTR. Declare Module Sub : USUBR. End UTR.
Module Ona : UTR.
  Module Sub.
    Module FF (X : FT) : RT.
      Module Inner : ST. Axiom a : nat. Definition q := a. End Inner.
    End FF.
  End Sub.
End Ona.
Module Nna := Ona.Sub.
Module Rna := Nna.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rna.Inner.q. reflexivity. Qed.
