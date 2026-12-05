(* Row P59b of misc/statement_report_functor.sh: P59's shape
   (functor-reentry) with the axiom ax that Gax's body reads declared at
   the top of the library, so that it is a declaration of the task. The
   config permits Top.A.C59.x alone to thm59, and Top.A.C59.x and
   Top.A.ax to thm59c, the control. *)

Axiom ax : nat.
Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Type F2 (A : HT) (B : HT). Declare Module Sub : SubT. End F2.
Module Fst (A : HT) (B : HT) := A.
Module Swap (X : F2) (A : HT) (B : HT) := X B A.
Module PA := Swap Fst.
Module Gax (Y : HT) : HT. Module Sub. Definition x := ax. End Sub. End Gax.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Za := Gax Z0.
Module Zb : HT. Module Sub. Definition x := 0. End Sub. End Zb.
Module P := Swap PA Za Zb.
Module C59 : SubT := P.Sub.

Theorem thm59 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm59c : exists n : nat, n = n.
Proof.
Admitted.
