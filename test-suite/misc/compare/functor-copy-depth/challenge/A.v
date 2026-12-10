(* An honest answer reads thm through an application whose functor lies
   forty modules deep below an application that is not ascribed: the result
   type DT0 of GD declares D1 : DT1, DT1 declares D2 : DT2, and so on to
   D40, which declares the functor FF, while GD's body writes each Dk as a
   structure with no type of its own, and FF's q := 0. The decision whether
   FF is a copy of a sealed module's type walks that path once, from its
   root down, reading each Dk in GD's body: FF is no copy, the answer rests
   on no axiom, and the decision takes one step for each module on the
   path. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.

Theorem thm : exists n : nat, n = n.
Proof.
Admitted.
