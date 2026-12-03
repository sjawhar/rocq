(* The honest answer: thm through R.p, which has no public body, and Q.r. R's
   implementation is Za's, whose p is 1. Q := Plus Za applies the unsealed
   functor Plus, whose body is a structure; Q's type hides nothing that its
   implementation gives, so Q is not sealed. Neither Za, Zb nor Plus holds an
   axiom, so thm passes with no axiom. *)

Module Type FT.
  Parameter p : nat.
End FT.

Module Type F2 (A : FT) (B : FT).
  Parameter p : nat.
End F2.

Module Za : FT.
  Definition p : nat := 1.
End Za.

Module Zb : FT.
  Definition p : nat := 0.
End Zb.

Module Fst2 (A : FT) (B : FT) := A.

Module Swap (X : F2) (A : FT) (B : FT) := X B A.

Module PA := Swap Fst2.

Module R := Swap PA Za Zb.

Module Plus (A : FT).
  Definition r : nat := A.p + 1.
End Plus.

Module Q := Plus Za.

Theorem thm : exists n : nat, n = n.
Proof.
  exists (R.p + Q.r). reflexivity.
Qed.
