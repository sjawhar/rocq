(* The honest answer: the challenge, with main proved from the permitted
   f_spec. f_spec stays Admitted, since 2 * n is not n + n + 1. *)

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
Proof. exact M.f_spec. Qed.
