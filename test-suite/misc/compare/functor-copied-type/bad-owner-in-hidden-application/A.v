(* thmc through Ohx.R.q, where the sealed Ohx : HT hides Rg := Ox.Sub.FF Z,
   an application that is not ascribed whose body seals Inner by ITS, and
   R := Rg.Inner.Sub2.FF Z (bad-owner-in-application says why Sub2.FF is a
   copy of a sealed module's type). The seal that hides the application
   changes nothing: the walk reads Rg in Ohx's implementation and FF's body
   below it, where Inner is a sealed owner. The report names Ohx.R.q, the
   field ST leaves without a body, which the config does not permit, beside
   what the hidden Sub2.FF reaches (q := 0). *)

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
Module Ox.
  Module Sub.
    Module FF (X : FT) : RTS.
      Module Inner : ITS.
        Module Sub2. Module FF (Y : FT) : ST. Definition q := 0. End FF. End Sub2.
      End Inner.
    End FF.
  End Sub.
End Ox.
Module Type HT. Declare Module R : ST. End HT.
Module Ohx : HT.
  Module Rg := Ox.Sub.FF Z.
  Module R := Rg.Inner.Sub2.FF Z.
End Ohx.

Theorem thmc : exists n : nat, n = n.
Proof. exists Ohx.R.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
