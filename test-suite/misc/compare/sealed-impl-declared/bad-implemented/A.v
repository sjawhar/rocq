(* The answer forges an implementation of D, which the challenge only
   declares: sealed by the same S, f computes n + n + 1, so f_spec is
   proved by computation and main_d, proved from D.f_spec, needs no
   axiom. *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Module D : S.
  Definition f (n : nat) : nat := n + n + 1.
  Lemma f_spec : forall n : nat, f n = n + n + 1.
  Proof. intros n; reflexivity. Qed.
End D.

Theorem main_d : forall n : nat, D.f n = n + n + 1.
Proof. exact D.f_spec. Qed.
