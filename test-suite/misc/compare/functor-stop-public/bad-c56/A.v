(* C56: C55 with the application at the top: thm6 through Top.A.M6.y,
   which the config permits to thm6, defined in M6's implementation as
   R6.c, R6 := F A. The stop at M6.y takes the earlier reading's node,
   whose reference to R6.c is in M6's implementation view; the closure
   reads it on as the rule gives it, R6's public declaration, FT's c, so
   thm6 fails on the axiom ax, which the config does not permit. thm1 is
   the challenge's, and passes. *)

Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type MSR. Declare Module R : FT. Parameter y : nat. End MSR.
Module M : MSR. Module R := F A. Definition y : nat := 0. End M.
Module R6 := F A.
Module Type MS. Parameter y : nat. End MS.
Module M6 : MS. Definition y : nat := R6.c. End M6.

Theorem thm1 : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thm6 : exists n : nat, n = n.
Proof. exists M6.y. reflexivity. Qed.
