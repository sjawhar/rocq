(* C54: an answer that proves thm through a plain sealed module M that
   declares the application R := F A, row F152's shape
   (statement_report_functor/AppIn.v). The sealing type FT gives c the body
   (fun _ => 0) ax while F's body gives it 0, and M's type shows R. y in M
   was typed against R's public declaration, not against F's body, so the
   closure reads FT's c, and thm fails on the axiom ax, which the config
   does not permit. A reading of F's body for R.c, as one that takes R for a
   module y was typed inside because it lies in M, names no axiom and
   passes. *)

Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type MSR. Declare Module R : FT. Parameter y : nat. End MSR.
Module M : MSR. Module R := F A. Definition y : nat := R.c. End M.

Theorem thm : exists n : nat, n = n.
Proof. exists M.y. reflexivity. Qed.
