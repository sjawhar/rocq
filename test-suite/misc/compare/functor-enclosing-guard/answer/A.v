(* C50 to C54 and C57 to C59, the honest answer: thm with no axiom. *)

Theorem thm : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
