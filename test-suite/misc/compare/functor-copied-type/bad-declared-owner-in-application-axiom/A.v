(* thma through Ra.q, Ra := Rfa.O.Sub.FF Z, with Rfa := GOa Z an
   application that is not ascribed whose body seals O by UT
   (bad-declared-owner-in-application says why Sub.FF is a copy of a sealed
   module's type), and the hidden FF defines q from the axiom a. The report
   names both Ra.q, the field ST leaves without a body, and Ra.a, the axiom
   the hidden implementation reaches; the config permits neither. *)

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
Module Type RTO. Declare Module O : UT. End RTO.
Module GOa (Y : FT) : RTO.
  Module O : UT.
    Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End O.
End GOa.
Module Rfa := GOa Z.
Module Ra := Rfa.O.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Ra.q. reflexivity. Qed.
