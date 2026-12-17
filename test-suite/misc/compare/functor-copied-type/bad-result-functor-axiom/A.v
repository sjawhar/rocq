(* thma through Sga.q, where Sga := Rga.G Z, Rga := Nga.FF Z, Nga := Oga.Sub,
   and the type UTG of the sealed Oga declares Sub, whose functor FF has the
   result type RTG, which declares the functor G (bad-result-functor says why
   Rga.G is a copy of a sealed module's type), and Oga's hidden G defines q
   from the axiom a. The report names both Sga.q, the field ST leaves without
   a body, and Sga.a, the axiom the hidden implementation reaches; the config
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
Module Type RTG. Declare Module G (Y : FT) : ST. End RTG.
Module Type USG. Declare Module FF (X : FT) : RTG. End USG.
Module Type UTG. Declare Module Sub : USG. End UTG.
Module Oga : UTG.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
    End FF.
  End Sub.
End Oga.
Module Nga := Oga.Sub.
Module Rga := Nga.FF Z.
Module Sga := Rga.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sga.q. reflexivity. Qed.
