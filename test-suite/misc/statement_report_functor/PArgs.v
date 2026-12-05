(* Row F97 (fa) of misc/statement_report_functor.sh, in the library
   T.PArgs: a sealed application R2 : T1 := Gd2 Ma Mb of a functor of two
   parameters declared with Declare Module, whose p's type reads the first
   argument only. The report names T.PArgs.R2.p and T.PArgs.Ma.ax, as Print
   Assumptions does; with the arguments bound in the other order it names
   R2.p alone. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG2 (A : T0) (B : T0). Parameter p : (fun _ : nat => nat) A.x. End FG2.
Declare Module Gd2 : FG2.
Module Type T1. Parameter p : nat. End T1.
Module Ma. Axiom ax : nat. Definition x := ax + 0. End Ma.
Module Mb. Definition x := 0. End Mb.
Module R2 : T1 := Gd2 Ma Mb.
Definition fa := R2.p.
Print Assumptions fa.
