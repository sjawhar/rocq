(* Rows C2 and C4 of misc/statement_report_functor.sh: the challenge
   declares FTh again, and no application of it. The config permits
   Pre.Shared.FThZ.a, the axiom of the pre-checked application, and
   Top.A.FThZ.a, which the challenge does not declare. *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.

Theorem thm : exists n : nat, n = n.
Proof.
Admitted.
