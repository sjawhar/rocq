(* Row F144 (fe) of misc/statement_report_functor.sh, in the library
   T.PEnv: PAlFun.v's F119 where the alias G := Fh is in the result type of
   a functor Gd declared with Declare Module, applied as De := Gd Me, so
   that the walk finds no module declared at De with that alias, and the
   environment holds it: Re : T1 := De.G Me is read in Fh's body, and the
   report names T.PEnv.Re.hax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Fh (X : T0). Axiom hax : nat. Definition p := hax. End Fh.
Module Type FGe (A : T0). Module G := Fh. End FGe.
Declare Module Gd : FGe.
Module Me. Definition x := 0. End Me.
Module De := Gd Me.
Module Re : T1 := De.G Me.
Definition fe := Re.p.
Print Assumptions fe.
