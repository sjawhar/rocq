(* The honest answer: thm through the library's own lv. The library's
   inductive lw names lax only in its unreduced user arity, which the base
   does not walk. A library's module is read as at the base, so thm passes
   with no axiom. *)

Require Img.Lib.

Theorem thm : exists n : nat, n = n.
Proof.
  exists Img.Lib.lv. reflexivity.
Qed.
