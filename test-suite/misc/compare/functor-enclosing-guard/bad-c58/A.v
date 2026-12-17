(* C58: C57 for an inductive, row F160's shape
   (statement_report_functor/SealIn.v): KT gives the constructor c of K's
   block the type (fun _ => nat) ax -> I while K gives it nat -> I; t in
   Outer's body, which matches on K.c, was typed against KT's block, so the
   closure reads it as the environment holds it, and thm fails on the axiom
   ax, which the config does not permit. A reading of K's block names no
   axiom and passes. *)

Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type KT. Inductive I : Set := c : (fun _ : nat => nat) ax -> I. End KT.
Module Type TS. Declare Module K : KT. Parameter t : nat. End TS.
Module Outer (Y : T0) : TS.
  Module K : KT. Inductive I : Set := c : nat -> I. End K.
  Definition t : nat := match K.c 0 with K.c n => n end.
End Outer.
Module O1 := Outer A.

Theorem thm : exists n : nat, n = n.
Proof. exists O1.t. reflexivity. Qed.
