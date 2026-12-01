(* The honest answer: thm through R.p, which has no public body; R's
   implementation is Za's, whose p is 1. Neither Za nor Zb holds an axiom,
   so thm passes with no axiom. *)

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

Theorem thm : exists n : nat, n = n.
Proof.
  exists (R.p). reflexivity.
Qed.
