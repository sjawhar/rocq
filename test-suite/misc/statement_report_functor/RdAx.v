(* Row F230 (f230) of misc/statement_report_functor.sh, library T.RdAx: the
   tester's trials19 shape (dispatch://BET-1404/comment/2c652fea-9b97-4f03-ad68-1a8d4183312c).
   The functor F reads its parameter's f, whose type PT0 gives no body; the
   argument A's own declaration gives f no body either, and the enclosing seal
   TS redeclares A with the opaque lemma KT2, while A's implementation of f
   rests on the axiom ax. The report reads A's implementation with the
   redeclaration and names T.RdAx.Ms.A.ax. This tree's Print Assumptions is
   closed here, which names too little: pinned, not required. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A0. End A0.
Module Type S1. Parameter q : nat. End S1.
Module Type PT0. Parameter f : nat. End PT0.
Module Type KT2. Lemma f : nat. Proof. exact 0. Qed. End KT2.
Module F (X : PT0) : S1. Definition q : nat := X.f + 0. End F.
Module Type TS. Declare Module A : KT2. Declare Module R : S1. End TS.
Module Ms : TS.
Module A : PT0.
  Axiom ax : nat.
  Definition f : nat := ax + 0.
End A.
Module R := F A.
End Ms.
Definition f230 : nat := Ms.R.q.
Print Assumptions f230.
