(* Row F235 (f235) of misc/statement_report_functor.sh, library T.RdOFix: row
   F231's shape in the body of the sealed functor Outer (Y : T0) : TS, read
   through O1 := Outer A0. A's own declaration gives f no body, TS redeclares A
   with the opaque lemma KT2, and A's implementation of f rests on the fixpoint
   g whose guard check is bypassed. The report reads A's implementation with the
   redeclaration and names the flag unsafe-fixpoint on T.RdOFix.O1.A.g. This
   tree's Print Assumptions is closed here, which names too little: pinned, not
   required. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A0. End A0.
Module Type S1. Parameter q : nat. End S1.
Module Type PT0. Parameter f : nat. End PT0.
Module Type KT2. Lemma f : nat. Proof. exact 0. Qed. End KT2.
Module F (X : PT0) : S1. Definition q : nat := X.f + 0. End F.
Module Type TS. Declare Module A : KT2. Declare Module R : S1. End TS.
Module Outer (Y : T0) : TS.
Module A : PT0.
  #[bypass_check(guard)] Fixpoint g (n : nat) : nat := g n.
  Definition f : nat := g 0.
End A.
Module R := F A.
End Outer.
Module O1 := Outer A0.
Definition f235 : nat := O1.R.q.
Print Assumptions f235.
