(* A sealed functor F, the module M that seals its application to X, and
   M2, its application with no seal of its own. F's body defines f as
   2 * n, so f_spec is false and stays Admitted. The config permits f and
   f_spec of M and of M2: the axiom closure of 07e45e36 does not read a
   functor application's implementation, and names both as axioms. Inside
   F, base and base_spec are hidden, and the type of base_spec names both
   the hidden base and the parameter A. G is a functor nothing applies,
   and TB, which nothing here uses, is the parameter type a bad answer
   gives it. The comparison must reach the functor's body, the argument of
   each application and the type of each parameter (dispatch://BET-2000). *)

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

Module F (A : T) : S.
  Definition f (n : nat) : nat := 2 * n.
  Definition base : nat := A.x.
  Lemma base_spec : base = A.x.
  Proof. Admitted.
  Lemma f_spec : forall n : nat, f n = n + n + 1.
  Proof. Admitted.
End F.

Module M : S := F X.

Module M2 := F X.

Module G (A : T).
  Definition g : nat := 0.
End G.

Theorem main : forall n : nat, M.f n = n + n + 1.
Proof.
Admitted.

Theorem main2 : forall n : nat, M2.f n = n + n + 1.
Proof.
Admitted.
