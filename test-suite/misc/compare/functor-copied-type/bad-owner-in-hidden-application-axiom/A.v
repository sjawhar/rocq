(* thma through Ohxa.R.q, where the sealed Ohxa : HT hides Rg := Oxa.Sub.FF Z
   and R := Rg.Inner.Sub2.FF Z (bad-owner-in-hidden-application says why
   Sub2.FF is a copy of a sealed module's type), and the hidden Sub2.FF
   defines q from the axiom a. The report names both Ohxa.R.q, the field ST
   leaves without a body, and Ohxa.R.a, the axiom the hidden implementation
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
Module Type ITS. Declare Module Sub2 : USUB. End ITS.
Module Type RTS. Declare Module Inner : ITS. End RTS.
Module Oxa.
  Module Sub.
    Module FF (X : FT) : RTS.
      Module Inner : ITS.
        Module Sub2.
          Module FF (Y : FT) : ST. Axiom a : nat. Definition q := a. End FF.
        End Sub2.
      End Inner.
    End FF.
  End Sub.
End Oxa.
Module Type HT. Declare Module R : ST. End HT.
Module Ohxa : HT.
  Module Rg := Oxa.Sub.FF Z.
  Module R := Rg.Inner.Sub2.FF Z.
End Ohxa.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Ohxa.R.q. reflexivity. Qed.
