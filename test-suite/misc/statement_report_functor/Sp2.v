(* Row F29 (f11s) of misc/statement_report_functor.sh, in the library
   T.Sp2: the source of dispatch://BET-1404/artifact/bet1404-pa-sp2-txt. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type PT. Declare Module F (X : FT) : ST. End PT.
Module Ps : PT. Module F (X : FT). Axiom a : nat. Definition q := a. End F. End Ps.
Module M11s := Ps.F Z.
Definition f11s := M11s.q.
Print Assumptions f11s.
