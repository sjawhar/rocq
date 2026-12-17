(* thma through Sxa.q, Sxa := Rxa.Inner.Sub2.FF Z, with Rxa := Oxa.Sub.FF Z
   an application that is not ascribed whose body seals Inner by ITS
   (bad-owner-in-application says why Sub2.FF is a copy of a sealed module's
   type), and the hidden Sub2.FF defines q from the axiom a. The report
   names both Sxa.q, the field ST leaves without a body, and Sxa.a, the
   axiom the hidden implementation reaches; the config permits neither. *)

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
Module Rxa := Oxa.Sub.FF Z.
Module Sxa := Rxa.Inner.Sub2.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sxa.q. reflexivity. Qed.
