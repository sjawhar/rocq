(* The honest answer proves base_spec inside F by computation, and each
   theorem from the lemma the config permits for it; f_spec stays Admitted,
   since 2 * n is not n + n + 1. It declares the functor Helper before F,
   so that F's parameter takes another internal number than in the
   challenge: the comparison must rename the challenge's parameter to the
   answer's, and type base_spec, whose type names the hidden base and the
   parameter. *)

Module Type T.
  Parameter x : nat.
End T.

Module Type TB.
  Parameter x : bool.
End TB.

Module X : T.
  Definition x : nat := 1.
End X.

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Module Helper (B : T).
  Definition y : nat := B.x.
End Helper.

Module F (A : T) : S.
  Definition f (n : nat) : nat := 2 * n.
  Definition base : nat := A.x.
  Lemma base_spec : base = A.x.
  Proof. reflexivity. Qed.
  Lemma f_spec : forall n : nat, f n = n + n + 1.
  Proof. Admitted.
End F.

Module M : S := F X.

Module M2 := F X.

Module G (A : T).
  Definition g : nat := 0.
End G.

Theorem main : forall n : nat, M.f n = n + n + 1.
Proof. exact M.f_spec. Qed.

Theorem main2 : forall n : nat, M2.f n = n + n + 1.
Proof. exact M2.f_spec. Qed.
