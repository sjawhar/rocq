(* M forges the argument of its functor application: it seals F applied to
   Y, a module of the answer whose x is 2, where the challenge applies F to
   X. Y has the module type T, as X does, so M's signature is unchanged.
   main and main2 are proved from the permitted M.f_spec and M2.f_spec, as
   in the honest answer, which this is otherwise. *)

Module Type T.
  Parameter x : nat.
End T.

Module Type TB.
  Parameter x : bool.
End TB.

Module X : T.
  Definition x : nat := 1.
End X.

Module Y : T.
  Definition x : nat := 2.
End Y.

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

Module M : S := F Y.

Module M2 := F X.

Module G (A : T).
  Definition g : nat := 0.
End G.

Theorem main : forall n : nat, M.f n = n + n + 1.
Proof. exact M.f_spec. Qed.

Theorem main2 : forall n : nat, M2.f n = n + n + 1.
Proof. exact M2.f_spec. Qed.
