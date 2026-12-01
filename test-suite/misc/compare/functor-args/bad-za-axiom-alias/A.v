(* The honest answer with Axiom a in Za's implementation, which Za.p uses,
   reached through RA := Fst2 Za Zb, where Fst2 (A) (B) := A: RA.p is Za's
   p, so thm rests on Za.a and fails. *)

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
  Axiom a : nat.
  Definition p : nat := a.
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
  exists (RA.p). reflexivity.
Qed.
