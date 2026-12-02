(* A head that is a functor parameter, bound to a sealed functor: R := Swap
   PA Za Zb with PA := Swap Fst, where Fst (A) (B) : ST is sealed, so R is
   Fst Za Zb. thm is a correct proof whose term names R.c alone, which ST
   gives an opaque body. The closure follows Swap's parameter X to the
   argument bound to it, PA, and PA's to Fst, so R is under Fst's seal; the
   checker cannot read R's implementation, so each object the closure
   reaches under R is an axiom, R.c among them, and thm fails. A closure
   that did not follow the parameter would read R.c's public body and pass
   thm. Fst's walk names nothing here, since a functor's own body is not
   walked; its Axiom ax is kept for a checker that reads applications,
   which must find it in R's implementation and fail naming it. *)

Module Type FT.
  Parameter p : nat.
End FT.

Module Type ST.
  Lemma c : nat.
  Proof. exact 0. Qed.
End ST.

Module Type F2 (A : FT) (B : FT).
  Lemma c : nat.
  Proof. exact 0. Qed.
End F2.

Module Za : FT.
  Definition p : nat := 1.
End Za.

Module Zb : FT.
  Definition p : nat := 0.
End Zb.

Module Fst (A : FT) (B : FT) : ST.
  Axiom ax : False.
  Definition c : nat := A.p.
End Fst.

Module Swap (X : F2) (A : FT) (B : FT) := X B A.

Module PA := Swap Fst.

Module R := Swap PA Za Zb.

Theorem thm : exists n : nat, n = n.
Proof.
  exists (R.c). reflexivity.
Qed.
