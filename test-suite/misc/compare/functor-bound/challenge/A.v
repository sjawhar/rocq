(* Rows C40 and C42 of misc/statement_report_functor.sh: the challenge
   declares the sealed R25 : S and R42 : S, and Cp : SY := FY Z, an
   application, so that Cp.y is a sealed parameter. The config permits
   Top.A.R25.x to thm40 and Top.A.Cp.y alone to thm42. *)

Module Type FT. Parameter p : nat. End FT.
Module Type S. Parameter x : nat. End S.
Module Type SY. Parameter y : nat. End SY.
Module Z : FT. Definition p := 0. End Z.
Module FY (X : FT) : SY. Definition y := 0. End FY.
Module Cp : SY := FY Z.
Module R25 : S. Definition x := 0. End R25.
Module R42 : S. Definition x := Cp.y. End R42.

Theorem thm40 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm42 : exists n : nat, n = n.
Proof.
Admitted.
