(* Row C41 of misc/statement_report_functor.sh: the challenge declares the
   sealed R25 : S, and the config permits its parameter Top.A.R25.x to
   thm41. *)

Module Type FT. Parameter p : nat. End FT.
Module Type S. Parameter x : nat. End S.
Module Z : FT. Definition p := 0. End Z.
Module R25 : S. Definition x := 0. End R25.

Theorem thm41 : exists n : nat, n = n.
Proof.
Admitted.
