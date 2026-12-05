(* C48, the honest answer: thm with no axiom. *)

Require Pre.Shared.

Theorem thm : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
