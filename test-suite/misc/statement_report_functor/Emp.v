(* Row E2 of misc/statement_report_functor.sh: row F1's declarations and a
   statement on FThZ.q, in the library T.Emp. forge.ml removes the field q
   from the body of FTh in the compiled Emp.vo, so the body FThZ applies
   holds no field the statement asks for. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
Definition e2 := FThZ.q.
