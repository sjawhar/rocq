(* thmc through Sgi3.q, where Sgi3 := Rgi3.G Z, Rgi3 := J3 Rg3,
   J3 (S : RTG) := S, Rg3 := Ng3.FF Z, Ng3 := Og3.Sub, with the type UTG of
   the sealed Og3 declaring Sub, whose functor FF has the result type RTG
   declaring the functor G. The identity application Rgi3 := J3 Rg3 leads to
   the copy Rg3, so Rgi3.G is a copy too: the report names Sgi3.q, the field
   ST leaves without a body, which the config does not permit, beside what
   Og3's hidden G reaches (q := 0). *)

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
Module Og3 : UTG.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Definition q := 0. End G.
    End FF.
  End Sub.
End Og3.
Module Ng3 := Og3.Sub.
Module Rg3 := Ng3.FF Z.
Module J3 (S : RTG) := S.
Module Rgi3 := J3 Rg3.
Module Sgi3 := Rgi3.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Sgi3.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
