(* C55: thm1 through Top.A.M.y, which the config permits to thm1 and
   which the environment declares without a body; M's implementation
   defines it as R.c, R := F A an application M declares and its type
   shows. FT gives R.c the body (fun _ => 0) ax, while F's body gives it 0.
   The -compare stop at M.y takes the node of the reading that does not
   enter functor applications, whose reference to M.R.c is in M's
   implementation view; the closure reads that reference on in the view
   the rule of the statement report gives it: y was typed against R's
   declaration in scope, its type FT, so the closure reads FT's c and thm1
   fails on the axiom ax, which the config does not permit, as it does with
   nothing
   permitted (C54) and as the reading that does not enter functor applications does.
   A stop that reads that reference in F's body names no axiom and passes.
   thm6 is the challenge's, and passes. *)

Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type MSR. Declare Module R : FT. Parameter y : nat. End MSR.
Module M : MSR. Module R := F A. Definition y : nat := R.c. End M.
Module R6 := F A.
Module Type MS. Parameter y : nat. End MS.
Module M6 : MS. Definition y : nat := 0. End M6.

Theorem thm1 : exists n : nat, n = n.
Proof. exists M.y. reflexivity. Qed.

Theorem thm6 : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
