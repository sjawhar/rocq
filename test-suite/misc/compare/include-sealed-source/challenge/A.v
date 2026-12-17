(* An Include of a module, read with no functor application. A1 includes
   A0 : T, sealed, whose hidden q rests on the axiom ax; B1 includes B0 : T,
   sealed, whose hidden q is 0; C1 includes C0, which no type seals, whose q
   rests on the axiom cx. The kernel gives A1.q and B1.q the bodies A0.q and
   B0.q, which the closure follows to the source's implementation, and C1.q
   C0.q's own body cx, as Print Assumptions reads them. The config permits
   nothing. *)

Module Type T. Parameter q : nat. End T.
Module A0 : T. Axiom ax : nat. Definition q := ax. End A0.
Module A1. Include A0. End A1.
Module B0 : T. Definition q := 0. End B0.
Module B1. Include B0. End B1.
Module C0. Axiom cx : nat. Definition q := cx. End C0.
Module C1. Include C0. End C1.

Theorem thma : exists n : nat, n = n.
Proof.
Admitted.

Theorem thmc : exists n : nat, n = n.
Proof.
Admitted.

Theorem thmu : exists n : nat, n = n.
Proof.
Admitted.
