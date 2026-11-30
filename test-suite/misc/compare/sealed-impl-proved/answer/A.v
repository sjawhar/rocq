(* The honest answer proves two_spec and f_double by computation, and
   double from f_double, so double passes with no axiom. *)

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
    Definition z : nat := 1.
  End sub.
End M.

Theorem double : forall n : nat, M.f n = n + (n + 0).
Proof. exact M.f_double. Qed.
