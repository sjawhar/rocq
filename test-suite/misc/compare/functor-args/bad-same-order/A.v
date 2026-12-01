(* The same functor applied twice with its arguments in the same order (R1
   and R2 := Fst Za Zb), and the partial application PA applied later (R3 :=
   PA Za Zb, which is Fst Zb Za). With an axiom in both Za and Zb, R1.q and
   R2.q rest on Za.a and R3.q on Zb.b, so thm fails naming both. *)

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

Module R1 := Fst Za Zb.

Module R2 := Fst Za Zb.

Module R3 := PA Za Zb.

Theorem thm : exists n : nat, n = n.
Proof.
  exists (R1.q + R2.q + R3.q). reflexivity.
Qed.
