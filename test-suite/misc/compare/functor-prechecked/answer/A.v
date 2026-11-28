(* C4, the honest answer: thm through Pre.Shared.FThZ.q, whose
   implementation in the pre-checked library reaches Pre.Shared.FThZ.a,
   which the config permits. *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.

Theorem thm : exists n : nat, n = n.
Proof. exists Pre.Shared.FThZ.q. reflexivity. Qed.
