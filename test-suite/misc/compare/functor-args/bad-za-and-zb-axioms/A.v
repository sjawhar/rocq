(* An axiom in both Za and Zb: R.q is Fst's q of Za, so thm rests on Za.a
   and not on Zb.b, and fails naming Za.a alone. *)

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
  Axiom b : nat.
  Definition p : nat := b.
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
