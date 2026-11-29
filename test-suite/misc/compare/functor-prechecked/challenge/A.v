(* Rows C2, C4 and C21 of misc/statement_report_functor.sh: the challenge
   declares FTh again, and no application of it. The config permits
   Pre.Shared.FThZ.a, the axiom of the pre-checked application,
   Top.A.FThZ.a, which the challenge does not declare, and
   Pre.Shared.O21.C.x, a parameter of a module that the pre-checked
   library's sealed module O21 hides. *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.

Theorem thm : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm21 : exists n : nat, n = n.
Proof.
Admitted.
