(* bad-param-undef with the hidden constant in a module of the type: FTS
   declares Sub : SubT, where SubT declares ax : False and c : nat with no
   body; K's Sub declares Axiom ax : False and gives c the body 0. thm is a
   correct proof whose term names R.Sub.c alone. Nothing at the top of R's
   type is hidden, but R.Sub's type leaves c without a body where its
   implementation, K.Sub's, defines it, so R is sealed: the closure walks R's
   implementation, names Top.A.K.Sub.ax, and thm fails. A closure that looked
   only at the top of R's type would read R.Sub.c's body from K.Sub, 0, name
   nothing, and pass thm. *)

Module Type E0.
End E0.

Module E : E0.
End E.

Module Type SubT.
  Parameter ax : False.
  Parameter c : nat.
End SubT.

Module Type FTS (X : E0).
  Declare Module Sub : SubT.
End FTS.

Module K.
  Module Sub.
    Axiom ax : False.
    Definition c : nat := 0.
  End Sub.
End K.

Module F0 (X : E0) := K.

Module W (H : FTS) (Y : E0) := H Y.

Module R := W F0 E.

Theorem thm : exists n : nat, n = n.
Proof.
  exists R.Sub.c. reflexivity.
Qed.
