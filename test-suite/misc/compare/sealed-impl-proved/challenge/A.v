(* An honest task with a sealed module whose implementation holds Admitted
   lemmas the answer may prove. f is two * n, which computes to
   n + (n + 0), so f_double is true and double needs no axiom. two,
   two_spec, sub and the module sub are hidden by the seal, and the label
   sub names both a constant and a module. The comparison must check each
   hidden field, and accept a proof where the challenge has an Admitted
   proposition (dispatch://BET-2000). *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_double : forall n : nat, f n = n + (n + 0).
End S.

Module M : S.
  Definition two : nat := 2.
  Definition f (n : nat) : nat := two * n.
  Lemma two_spec : two = 2.
  Proof. Admitted.
  Lemma f_double : forall n : nat, f n = n + (n + 0).
  Proof. Admitted.
  Definition sub : nat := 0.
  Module sub.
    Definition z : nat := 1.
  End sub.
End M.

Theorem double : forall n : nat, M.f n = n + (n + 0).
Proof.
Admitted.
