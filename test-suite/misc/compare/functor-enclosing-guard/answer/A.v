(* C50 to C54, C57 to C59 and C61 to C76, the honest answer: thm with no
   axiom. *)

Theorem thm : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
