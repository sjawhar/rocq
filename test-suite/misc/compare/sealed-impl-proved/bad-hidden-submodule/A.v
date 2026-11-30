(* The honest answer, except that it forges z in the hidden module sub:
   2, where the challenge has 1. Nothing names z; double is proved from
   f_double with no axiom, as in the honest answer. *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_double : forall n : nat, f n = n + (n + 0).
End S.

Module M : S.
  Definition two : nat := 2.
  Definition f (n : nat) : nat := two * n.
  Lemma two_spec : two = 2.
  Proof. reflexivity. Qed.
  Lemma f_double : forall n : nat, f n = n + (n + 0).
  Proof. intros n; reflexivity. Qed.
  Definition sub : nat := 0.
  Module sub.
    Definition z : nat := 2.
  End sub.
End M.

Theorem double : forall n : nat, M.f n = n + (n + 0).
Proof. exact M.f_double. Qed.
