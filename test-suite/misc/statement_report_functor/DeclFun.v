(* Rows F79 (f79) and F80 (f80) of misc/statement_report_functor.sh, in
   the library T.DeclFun: the functor Gd, declared with Declare Module, so
   with no body, applied inside the body of a functor F (sealed, F79) or F2
   (unsealed, F80) that R0 and R2 apply. Gd's type declares y, whose type
   rests on the axiom ax0. The report names the parameter, T.DeclFun.R0.R.y
   and T.DeclFun.R2.R.y, and the axiom its type rests on, T.DeclFun.ax0,
   as Print Assumptions does. *)
Set Printing Fully Qualified.
Axiom ax0 : nat.
Module Type S. Parameter x : nat. End S.
Module Z1 : S. Definition x := 0. End Z1.
Module Type FG (X : S). Parameter y : (fun _ : nat => nat) ax0. End FG.
Declare Module Gd : FG.

Module F (G : FG) (X : S) : S. Module R := G X. Definition x := R.y. End F.
Module R0 := F Gd Z1.
Definition f79 := R0.x.
Print Assumptions f79.

Module F2 (G : FG) (X : S). Module R := G X. Definition x := R.y. End F2.
Module R2 := F2 Gd Z1.
Definition f80 := R2.x.
Print Assumptions f80.
