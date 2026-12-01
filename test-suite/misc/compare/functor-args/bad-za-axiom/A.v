(* The honest answer with Axiom a in Za's implementation, which Za.p uses.
   R.q is Fst's q of Za, so thm rests on Za.a and fails. A reading that bound
   Swap's parameters of the first entry again in the second would read Zb
   and name nothing. *)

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
  exists (R.q). reflexivity.
Qed.
