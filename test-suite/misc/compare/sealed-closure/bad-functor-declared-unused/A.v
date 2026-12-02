(* A24U: the answer's sealed M declares the functor F in its signature SD
   (Declare Module F (X : E0) : U) and implements it with no signature of
   its own; M's implementation also holds Axiom unused : False outside F,
   which no term uses. thm is a correct proof whose term names N.p, where N
   := M.F E. N's head M.F lies in M, so N is under M's seal: the closure
   walks every declaration of M's implementation and names M.unused, and,
   since the checker cannot read N's implementation, each object it reaches
   under N is an axiom too. thm fails. U leaves N.p without a body, so thm
   fails under any closure of this checker: a closure that did not walk M
   fails naming N.p, and only the reason tells the two apart
   (bad-functor-declared-unused-public tells them apart by the verdict). *)

Require Img.Logic Img.Lib.

Module Type SG.
  Parameter v : nat.
End SG.

Module G : SG.
  Parameter hidden : nat.
  Definition v : nat := 0.
End G.

Module Type S1.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 0.
End S1.

Module Type E0.
End E0.

Module E : E0.
End E.

Module Type U.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Parameter p : True.
End U.

Module Type SD.
  Declare Module F (X : E0) : U.
End SD.

Module M : SD.
  Axiom unused : False.
  Module F (X : E0).
    Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
    Definition p : True := match c with exist _ _ _ => I end.
  End F.
End M.

Module N := M.F E.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : True) => real_proof) N.p).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  exact ((fun (_ : Img.Lib.LC.h = 1) (n : nat) => eq_refl n) Img.Lib.LC.u).
Qed.
