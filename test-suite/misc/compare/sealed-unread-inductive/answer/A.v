(* The honest answer: a correct proof of thm that names nothing of M. *)

Module Type EMPTY.
End EMPTY.

Module Empty.
End Empty.

Module FT (Z : EMPTY).
  Inductive t : Set := tk : t.
End FT.

Module Type ST.
  Inductive t : Set := tk : t.
End ST.

Module Type SM.
  Declare Module A : ST.
End SM.

Module M : SM.
  Module A := FT Empty.
End M.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact real_proof.
Qed.
