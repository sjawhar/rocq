(* thmc through Rn.Inner.q, where Rn := Nn.FF Z, Nn := On.Sub, and the type
   UTR of the sealed On declares Sub, whose functor FF has the result type RT,
   which declares the submodule Inner : ST. Nn.FF is a copy of a sealed
   module's type, and Rn.Inner a module below its application: the report
   names Rn.Inner.q, the field RT leaves without a body, which the config does
   not permit, beside what On's hidden Sub.FF reaches (Inner.q := 0). *)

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
Module On : UTR.
  Module Sub.
    Module FF (X : FT) : RT. Module Inner : ST. Definition q := 0. End Inner. End FF.
  End Sub.
End On.
Module Nn := On.Sub.
Module Rn := Nn.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rn.Inner.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
