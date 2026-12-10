(* thmc through Sg.q, where Sg := Rg.G Z and Rg := Ng.FF Z, Ng := Og.Sub,
   with the type UTG of the sealed Og declaring Sub, whose functor FF has the
   result type RTG, which declares the functor G. Ng.FF is a copy of a sealed
   module's type, so Rg's result is RTG's text, and its functor Rg.G, which
   the environment holds with no body, is a copy too: the report names Sg.q,
   the field ST leaves without a body, which the config does not permit,
   beside what Og's hidden G reaches (q := 0). *)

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
Module Og : UTG.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Definition q := 0. End G.
    End FF.
  End Sub.
End Og.
Module Ng := Og.Sub.
Module Rg := Ng.FF Z.
Module Sg := Rg.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Sg.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
