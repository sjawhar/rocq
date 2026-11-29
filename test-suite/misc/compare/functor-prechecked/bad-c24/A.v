(* C24: thm through Pre.Shared.FThPZ.q, whose implementation in the
   pre-checked library reaches the axiom FThPZ.a, which the config permits,
   and, through a's type P, the axiom FThPZ.b, which it does not. The
   closure reads a's type: a permitted axiom is a stop only where the
   closure named it before it read functor applications, and that closure
   names FThPZ.q. *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.

Theorem thm : exists n : nat, n = n.
Proof. exists Pre.Shared.FThPZ.q. reflexivity. Qed.

Theorem thm21 : exists n : nat, n = n.
Proof. exists Pre.Shared.O21.y. reflexivity. Qed.
