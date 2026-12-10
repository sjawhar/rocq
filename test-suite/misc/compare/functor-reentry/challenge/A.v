(* Row P59 of misc/statement_report_functor.sh: the shape of row F59
   (Cap.v). P := Swap PA Za Zb enters Swap again, through PA := Swap Fst,
   with its arguments in another order, so that P.Sub is Za.Sub, whose x
   rests on the axiom Za.Sub.ax, and the sealed C59 : SubT := P.Sub. The
   config permits Top.A.C59.x alone to thm59, and Top.A.C59.x and
   Top.A.Za.Sub.ax to thm59c, which cannot pass (bad-p59/A.v says why). *)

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
Proof.
Admitted.

Theorem thm59c : exists n : nat, n = n.
Proof.
Admitted.
