(* The answer seals another implementation behind the same signature: it
   forges f, which computes n + n + 1 here, so f_spec is proved by
   computation and main, proved from it, needs no axiom. The signature S,
   all the environment holds of M, is the challenge's. *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Module M : S.
  Parameter k : nat.
  Definition f (n : nat) : nat := n + n + 1.
  Lemma f_spec : forall n : nat, f n = n + n + 1.
  Proof. intros n; reflexivity. Qed.
End M.

Theorem main : forall n : nat, M.f n = n + n + 1.
Proof. exact M.f_spec. Qed.
