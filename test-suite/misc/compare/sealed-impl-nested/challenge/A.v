(* A module sealed by S, nested three ways: O.M is sealed inside a module
   that is not sealed; P.N is sealed inside a sealed module whose signature
   exports it; Q.H is sealed inside a sealed module whose signature hides
   it and exports only g, defined as H.f. Each f computes 2 * n, so each
   lemma about it is false and stays Admitted, and the config permits the
   lemma each theorem is proved from. The comparison must reach each of
   these implementations (dispatch://BET-2000). *)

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
    Definition f (n : nat) : nat := 2 * n.
    Lemma f_spec : forall n : nat, f n = n + n + 1.
    Proof. Admitted.
  End H.
  Definition g : nat -> nat := H.f.
  Lemma g_spec : forall n : nat, g n = n + n + 1.
  Proof. Admitted.
End Q.

Theorem main_o : forall n : nat, O.M.f n = n + n + 1.
Proof.
Admitted.

Theorem main_p : forall n : nat, P.N.f n = n + n + 1.
Proof.
Admitted.

Theorem main_q : forall n : nat, Q.g n = n + n + 1.
Proof.
Admitted.
