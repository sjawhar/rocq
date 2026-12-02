(* An application whose functor's body is not a module path, which the
   closure does not read. R := Swap PA Za Zb with PA := Swap Fst, where
   Fst (A) (B) : ST is sealed and its q is A.p, so R is Fst Za Zb and R.q is
   Za.p, which rests on Za's Axiom a. The closure cannot read R's
   implementation, so R.q is an axiom and thm fails naming R.q. The case is
   kept for a checker that reads such applications: one that bound Fst's
   parameters wrongly would read Zb's p and pass, where thm must fail
   naming Za's a. *)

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

Theorem thm : exists n : nat, n = n.
Proof.
  exists (R.q). reflexivity.
Qed.
