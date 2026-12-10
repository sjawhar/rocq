(* C57: an answer that proves thm through row F158's shape
   (statement_report_functor/SealIn.v): a module K sealed by KT inside the
   body of the sealed functor Outer, read through O1 := Outer A. KT gives g
   the body (fun _ => 0) ax while K gives it 0; t in Outer's body was typed
   against KT's g, so the closure reads KT's g, as the environment holds it,
   and thm fails on the axiom ax, which the config does not permit. A
   reading of K's implementation for O1.K.g, as one that takes K for a
   module t was typed inside because it lies in Outer's body, names no
   axiom and passes. *)

Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type KT. Definition g : nat := (fun _ : nat => 0) ax. End KT.
Module Type TS. Declare Module K : KT. Parameter t : nat. End TS.
Module Outer (Y : T0) : TS.
  Module K : KT. Definition g : nat := 0. End K.
  Definition t : nat := K.g.
End Outer.
Module O1 := Outer A.

Theorem thm : exists n : nat, n = n.
Proof. exists O1.t. reflexivity. Qed.
