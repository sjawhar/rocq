(* A route through a functor parameter's type that leaves a constant
   opaque: W (H : FTO) (Y : E0) := H Y and R := W F0 E, where F0 (X : E0) := K.
   FTO declares ax : False and gives c an opaque body; K declares Axiom ax :
   False and gives c the body 0. thm is a correct proof whose term names R.c
   alone. R's type, FTO's, leaves c opaque where its implementation, K's,
   defines it, so R is sealed: the closure walks R's implementation, names
   Top.A.K.ax, and thm fails. A closure that took only a constant without a
   body as hidden would read R.c's opaque public body, name nothing, and pass
   thm. *)

Module Type E0.
End E0.

Module E : E0.
End E.

Module Type FTO (X : E0).
  Parameter ax : False.
  Lemma c : nat.
  Proof. exact 0. Qed.
End FTO.

Module K.
  Axiom ax : False.
  Definition c : nat := 0.
End K.

Module F0 (X : E0) := K.

Module W (H : FTO) (Y : E0) := H Y.

Module R := W F0 E.

Theorem thm : exists n : nat, n = n.
Proof.
  exists R.c. reflexivity.
Qed.
