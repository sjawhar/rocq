(* Rows F53 to F58 of misc/statement_report_functor.sh, in the library
   T.Shapes: the module shapes of dispatch://BET-1671/artifact/pa-shapes-txt,
   each in a module of its own, S3 (f53), S2 (f54), S2b (f55), S2i (f56), S4
   (f57) and S5 (f58); its S1 is row F22. In S3 a functor is entered again
   with its arguments in another order, and Print Assumptions names nothing
   there (dispatch://BET-1707), where the report names Za.a. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Type FSIG (X : FT). Parameter q : nat. End FSIG.

Module S3.
  Module Type F2 (A : FT) (B : FT). Parameter q : nat. End F2.
  Module Za : FT. Axiom a : nat. Definition p := a. End Za.
  Module Zb : FT. Definition p := 0. End Zb.
  Module Fst (A : FT) (B : FT) : ST. Definition q := A.p. End Fst.
  Module Swap (X : F2) (A : FT) (B : FT) := X B A.
  Module PA := Swap Fst.
  Module R := Swap PA Za Zb.
End S3.
Definition f53 := S3.R.q.
Print Assumptions f53.

Module S2.
  Module Z0 : FT. Definition p := 0. End Z0.
  Module Zfix : FT. Axiom afix : nat. Definition p := afix. End Zfix.
  Module FTh (X : FT) : ST. Definition q := X.p. End FTh.
  Module G (X : FSIG). Module Ap (Y : FT) := X Y. End G.
  Module R2 := G FTh.
  Module K (V : FT) := R2.Ap Zfix.
  Module R1 := G K.
  Module S := R1.Ap Z0.
End S2.
Definition f54 := S2.S.q.
Print Assumptions f54.

Module S2b.
  Module Z0 : FT. Axiom a0 : nat. Definition p := a0. End Z0.
  Module Zfix : FT. Definition p := 0. End Zfix.
  Module FTh (X : FT) : ST. Definition q := X.p. End FTh.
  Module G (X : FSIG). Module Ap (Y : FT) := X Y. End G.
  Module R2 := G FTh.
  Module K (V : FT) := R2.Ap Zfix.
  Module R1 := G K.
  Module S := R1.Ap Z0.
End S2b.
Definition f55 := S2b.S.q.
Print Assumptions f55.

Module S2i.
  Module Z0 : FT. Definition p := 0. End Z0.
  Module Zfix : FT.
    Axiom afix : nat. Inductive TT : Prop := tt (y := afix).
    Definition p : nat := match tt with tt y => y end.
  End Zfix.
  Module FTh (X : FT) : ST. Definition q := X.p. End FTh.
  Module G (X : FSIG). Module Ap (Y : FT) := X Y. End G.
  Module R2 := G FTh.
  Module K (V : FT) := R2.Ap Zfix.
  Module R1 := G K.
  Module S := R1.Ap Z0.
End S2i.
Definition f56 := S2i.S.q.
Print Assumptions f56.

Module S4.
  Module Zb : FT. Axiom b : nat. Definition p := b. End Zb.
  Module Zc : FT. Axiom c : nat. Definition p := c. End Zc.
  Module G (X : FT).
    Module A (Y : FT) : ST. Definition q := X.p + Y.p. End A.
    Module B (W : FT) := A W.
  End G.
  Module R := G Zb. Module S := R.B Zc.
End S4.
Definition f57 := S4.S.q.
Print Assumptions f57.

Module S5.
  Module Z : FT. Axiom z : nat. Definition p := z. End Z.
  Module FTh (X : FT) : ST. Definition q := X.p. End FTh.
  Module Apply (X : FSIG) (Y : FT) := X Y.
  Module RA1 := Apply FTh Z.
End S5.
Definition f58 := S5.RA1.q.
Print Assumptions f58.
