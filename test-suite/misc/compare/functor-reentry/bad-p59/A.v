(* P59: thm59 through C59.x, permitted and the task's, whose
   implementation P.Sub.x rests on the axiom of Gax's body that Za := Gax Z0
   holds, which the config does not permit to thm59. The -compare stop at
   C59.x takes the node of the reading the closure had before rocqchk read
   functor applications; that reading binds each argument of Swap where
   the application writes it, as Print Assumptions does with the fix of
   dispatch://BET-1707, so it reads P as Za, and thm59 fails on that
   axiom. The closure names it Top.A.P.Sub.ax, under P, which reaches Za
   through the identity-like Fst (the F37 class of
   misc/statement_report_functor.sh). A reading that joins each argument's
   binding onto the one in scope reads P.Sub as Zb.Sub, whose x is 0, and
   passes thm59. thm59c, to which Za.Sub.ax is permitted too, fails as
   well, and cannot pass: the axiom is named Top.A.P.Sub.ax, which the
   config does not permit, and a permitted axiom must be one the task
   declares, which a field of Gax's body that HT hides in a challenge file
   is not (checker/check_compare.ml, task_declares). The case
   functor-reentry-top (P59b) holds the passing control. *)

Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Type F2 (A : HT) (B : HT). Declare Module Sub : SubT. End F2.
Module Fst (A : HT) (B : HT) := A.
Module Swap (X : F2) (A : HT) (B : HT) := X B A.
Module PA := Swap Fst.
Module Gax (Y : HT) : HT. Module Sub. Axiom ax : nat. Definition x := ax. End Sub. End Gax.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Za := Gax Z0.
Module Zb : HT. Module Sub. Definition x := 0. End Sub. End Zb.
Module P := Swap PA Za Zb.
Module C59 : SubT := P.Sub.

Theorem thm59 : exists n : nat, n = n.
Proof. exists C59.x. reflexivity. Qed.

Theorem thm59c : exists n : nat, n = n.
Proof. exists C59.x. reflexivity. Qed.
