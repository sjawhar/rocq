(* A sealed module. The signature S exports f and a lemma f_spec about it;
   the implementation behind the seal defines f as 2 * n, so f_spec is
   false and stays Admitted. The config permits f_spec, the way a task
   hands the agent a given. An answer that seals another f behind the same
   signature makes f_spec true and main provable with no axiom, and the
   environment, which holds only the signature, cannot tell
   (dispatch://BET-2000). k is a field the signature hides and nothing
   names; the challenge leaves it open. *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Module M : S.
  Parameter k : nat.
  Definition f (n : nat) : nat := 2 * n.
  Lemma f_spec : forall n : nat, f n = n + n + 1.
  Proof. Admitted.
End M.

Theorem main : forall n : nat, M.f n = n + n + 1.
Proof.
Admitted.
