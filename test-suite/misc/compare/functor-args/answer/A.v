(* The honest answer: thm through R.q, which is Fst's q of Za, and RA.p,
   which is Za's p (RA := Fst2 Za Zb, Fst2 (A) (B) := A). Neither Za nor Zb
   holds an axiom, so thm passes with no axiom. *)

Module Type FT.
  Parameter p : nat.
End FT.

Module Type ST.
  Parameter q : nat.
End ST.

Module Type F2 (A : FT) (B : FT).
  Parameter q : nat.
End F2.

Module Za : FT.
  Definition p : nat := 1.
End Za.

Module Zb : FT.
  Definition p : nat := 0.
End Zb.

Module Fst (A : FT) (B : FT) : ST.
  Definition q : nat := A.p.
End Fst.

Module Swap (X : F2) (A : FT) (B : FT) := X B A.

Module PA := Swap Fst.

Module R := Swap PA Za Zb.

Module Fst2 (A : FT) (B : FT) := A.

Module RA := Fst2 Za Zb.

Theorem thm : exists n : nat, n = n.
Proof.
  exists (R.q + RA.p). reflexivity.
Qed.
