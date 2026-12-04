(* thma through Sgi3a.q, where Sgi3a := Rgi3a.G Z, Rgi3a := J3 Rg3a,
   J3 (S : RTG) := S, Rg3a := Ng3a.FF Z, Ng3a := Og3a.Sub
   (bad-result-identity-direct-functor says why Rgi3a.G is a copy of a
   sealed module's type), and Og3a's hidden G defines q from the axiom a.
   The report names both Sgi3a.q, the field ST leaves without a body, and
   Sgi3a.a, the axiom the hidden implementation reaches; the config permits
   neither. *)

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
Module Type RTG. Declare Module G (Y : FT) : ST. End RTG.
Module Type USG. Declare Module FF (X : FT) : RTG. End USG.
Module Type UTG. Declare Module Sub : USG. End UTG.
Module Og3a : UTG.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
    End FF.
  End Sub.
End Og3a.
Module Ng3a := Og3a.Sub.
Module Rg3a := Ng3a.FF Z.
Module J3 (S : RTG) := S.
Module Rgi3a := J3 Rg3a.
Module Sgi3a := Rgi3a.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sgi3a.q. reflexivity. Qed.
