(* Row F100 (fw) of misc/statement_report_functor.sh, in the library
   T.PWrap: a functor Gw defined by an expression that applies Gd1, a
   functor declared with Declare Module, applied under a seal
   (Rw : T1 := Gw Ma), so that the walk follows two functors to the
   declared one. The report names T.PWrap.Rw.p and T.PWrap.Ma.ax, as Print
   Assumptions does: the type read is Gd1's, the innermost. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Declare Module Gd1 : FG1.
Module Type T1. Parameter p : nat. End T1.
Module Ma. Axiom ax : nat. Definition x := ax + 0. End Ma.
Module Gw (X : T0) := Gd1 X.
Module Rw : T1 := Gw Ma.
Definition fw := Rw.p.
Print Assumptions fw.
