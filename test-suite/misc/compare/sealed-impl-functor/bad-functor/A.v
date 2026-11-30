(* The body of the sealed functor F forges f: it computes n + n + 1, so
   f_spec is proved by computation, and main and main2, proved from
   M.f_spec and M2.f_spec, need no axiom. The rest is the honest
   answer. *)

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
  Definition f (n : nat) : nat := n + n + 1.
  Definition base : nat := A.x.
  Lemma base_spec : base = A.x.
  Proof. reflexivity. Qed.
  Lemma f_spec : forall n : nat, f n = n + n + 1.
  Proof. intros n; reflexivity. Qed.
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
