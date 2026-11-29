(* C41, the honest answer: it implements the permitted, task-declared R25
   as G Z, an application of a functor of its own whose body holds the
   axiom bad, which the config does not permit. The comparator does not
   compare a sealed module's implementation, and the reading the closure
   had before rocqchk read functor applications does not read an
   application of a functor that a structure implements: the stop at
   R25.x takes R25.x's declaration, and thm41 passes, as at the base,
   which names R25.x. *)

Module Type FT. Parameter p : nat. End FT.
Module Type S. Parameter x : nat. End S.
Module Z : FT. Definition p := 0. End Z.
Module G (X : FT) : S. Axiom bad : nat. Definition x := bad. End G.
Module R25 : S := G Z.

Theorem thm41 : exists n : nat, n = n.
Proof. exists R25.x. reflexivity. Qed.
