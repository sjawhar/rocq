(* bad-param-signature with the parameter applied in a structure: W (H :
   FSA) (Y : E0) holds N := H Y, and R := W F0 E. R.N.u has no public body,
   and the closure takes it from the implementation, K's u, so it walks R,
   the outermost module of R.N.u's path, names Top.A.K.ax, and thm fails.
   A closure that took only a functor parameter at the head of an
   application for a seal would not read N := H Y inside W's structure, and
   would pass thm. *)

Module Type E0.
End E0.

Module E : E0.
End E.

Module Type FSA (X : E0).
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End FSA.

Module K.
  Axiom ax : False.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 1 (or_intror ax).
  Definition h : nat := 1.
  Definition u : h = 1 := eq_refl.
End K.

Module F0 (X : E0) := K.

Module W (H : FSA) (Y : E0).
  Module N := H Y.
End W.

Module R := W F0 E.

Definition goal_proof : 0 = 1 :=
  match proj2_sig R.N.c with
  | or_introl e => eq_trans (eq_sym e) R.N.u
  | or_intror f => False_rect _ f
  end.

Theorem thm : exists n : nat, n = n.
Proof.
  exfalso. exact (O_S 0 goal_proof).
Qed.
