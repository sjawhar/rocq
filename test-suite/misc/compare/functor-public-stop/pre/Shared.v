(* The library the config declares pre-checked, for row C48 of
   misc/statement_report_functor.sh: the argument Mm is sealed by TM, which
   gives x the definition 0, while Mm's implementation of x reads the axiom
   ax; F's body defines c, whose type reads its parameter's x, and p := c;
   R : T1 := F Mm hides c, so that the environment does not declare R.c. *)

Module Type T0. Parameter x : nat. End T0.
Module Type TM. Definition x : nat := 0. End TM.
Module Mm : TM. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End Mm.
Module Type T1. Parameter p : nat. End T1.
Module F (A : T0). Definition c : (fun _ : nat => nat) A.x := 0. Definition p : nat := c. End F.
Module R : T1 := F Mm.
