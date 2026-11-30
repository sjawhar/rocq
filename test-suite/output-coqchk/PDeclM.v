(* The Axioms summary of applications of a functor declared with Declare
   Module whose type defines a field (p) from its parameter's x, and
   declares another (q) and a submodule (Sub), sealed (Rm) and not (Ru). The
   order of the list is pinned too: Rm.p, which Rm's type leaves without a
   body, comes in the environment's order, not with the application's
   names. *)
Module Type T0. Parameter x : nat. End T0.
Module Type FGm (A : T0). Definition p : nat := A.x. Parameter q : nat. Declare Module Sub : T0. End FGm.
Declare Module Gm : FGm.
Module Type T1. Parameter p : nat. End T1.
Module Mm. Axiom ax : nat. Definition x := ax + 0. End Mm.
Module Rm : T1 := Gm Mm.
Definition fm := Rm.p.
Module Ru := Gm Mm.
Definition fu := Ru.p.
Definition fs := Ru.Sub.x.
