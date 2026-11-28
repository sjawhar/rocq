(* Rows F31 to F33 of misc/statement_report_functor.sh: row F1's functor and
   application, in a library, T.Lib, other than the statement's (Use.v). *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
