(* thmu through C1.q, which C1 includes from C0, which no type seals, whose q
   rests on the axiom cx: the report names C0.cx, which the config does not
   permit. *)

Module Type T. Parameter q : nat. End T.
Module A0 : T. Axiom ax : nat. Definition q := ax. End A0.
Module A1. Include A0. End A1.
Module B0 : T. Definition q := 0. End B0.
Module B1. Include B0. End B1.
Module C0. Axiom cx : nat. Definition q := cx. End C0.
Module C1. Include C0. End C1.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thmu : exists n : nat, n = n.
Proof. exists C1.q. reflexivity. Qed.
