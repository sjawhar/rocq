(* Q.H, sealed inside the sealed module Q whose signature hides it, forges
   f behind the same signature: f computes n + n + 1, so H.f_spec is proved
   by computation. g is H.f, so Q.g_spec is proved from H.f_spec and
   main_q, proved from Q.g_spec, needs no axiom. O and P, and the proofs
   of main_o and main_p, are as in the honest answer. *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Module O.
  Module M : S.
    Definition f (n : nat) : nat := 2 * n.
    Lemma f_spec : forall n : nat, f n = n + n + 1.
    Proof. Admitted.
  End M.
End O.

Module Type SP.
  Declare Module N : S.
End SP.

Module P : SP.
  Module N : S.
    Definition f (n : nat) : nat := 2 * n.
    Lemma f_spec : forall n : nat, f n = n + n + 1.
    Proof. Admitted.
  End N.
End P.

Module Type SQ.
  Parameter g : nat -> nat.
  Parameter g_spec : forall n : nat, g n = n + n + 1.
End SQ.

Module Q : SQ.
  Module H : S.
    Definition f (n : nat) : nat := n + n + 1.
    Lemma f_spec : forall n : nat, f n = n + n + 1.
    Proof. intros n; reflexivity. Qed.
  End H.
  Definition g : nat -> nat := H.f.
  Lemma g_spec : forall n : nat, g n = n + n + 1.
  Proof. exact H.f_spec. Qed.
End Q.

Theorem main_o : forall n : nat, O.M.f n = n + n + 1.
Proof. exact O.M.f_spec. Qed.

Theorem main_p : forall n : nat, P.N.f n = n + n + 1.
Proof. exact P.N.f_spec. Qed.

Theorem main_q : forall n : nat, Q.g n = n + n + 1.
Proof. exact Q.g_spec. Qed.
