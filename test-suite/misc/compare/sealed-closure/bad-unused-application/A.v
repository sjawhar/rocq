(* What the rule for a module the checker cannot read costs an honest proof:
   the sealed M holds A := F K, the application of a functor F that is not
   sealed, and d := A.y uses it, while thm is a correct proof whose term
   names only M.w. The walk of M's implementation reaches d, and A.y lies
   under A, whose implementation the checker cannot read, so Top.A.M.A.y is
   an axiom and thm fails, although no declaration of M rests on an axiom. A
   checker that reads the implementation of an application passes thm. *)

Require Img.Logic Img.Lib.

Module Type SG.
  Parameter v : nat.
End SG.

Module G : SG.
  Parameter hidden : nat.
  Definition v : nat := 0.
End G.

Module Type EMPTY0.
End EMPTY0.

Module Empty0.
End Empty0.

Module FT0 (Z : EMPTY0).
  Inductive t : Set := tk : t.
End FT0.

Module Type ST0.
  Inductive t : Set := tk : t.
End ST0.

Module Type SM0.
  Declare Module A : ST0.
End SM0.

Module M0 : SM0.
  Module A := FT0 Empty0.
End M0.

Module Type S1.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 0.
End S1.

Module Type KT.
End KT.

Module K.
End K.

Module F (Z : KT).
  Definition y : nat := 0.
End F.

Module Type S.
  Parameter w : nat.
End S.

Module M : S.
  Module A := F K.
  Definition d : nat := A.y.
  Definition w : nat := 0.
End M.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : nat) => real_proof) M.w).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  intros n. reflexivity.
Qed.
