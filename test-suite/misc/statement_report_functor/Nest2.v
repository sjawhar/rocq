(* Row F28 (n1) of misc/statement_report_functor.sh, in the library
   T.Nest2: the source of dispatch://BET-1404/artifact/bet1404-pa-nest2-txt.
   n2 is no row's statement. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type SM. Declare Module Inner : ST. End SM.
Module FThM (X : FT) : SM. Module Inner. Axiom i : nat. Definition q := i. End Inner. End FThM.
Module A1 := FThM Z.
Definition n1 := A1.Inner.q.
Print Assumptions n1.
Module G (Y : FT).
  Module K (X : FT) : ST. Axiom k : nat. Definition q := k + Y.p. End K.
End G.
Module S1 := G Z.
Module R := S1.K Z.
Definition n2 := R.q.
Print Assumptions n2.
