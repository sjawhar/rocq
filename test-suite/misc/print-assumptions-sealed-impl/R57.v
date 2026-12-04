Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type PT0. Parameter f : nat. End PT0.
Module Type S1. Parameter q : nat. End S1.
Module F (X : PT0) : S1. Definition q := X.f + 0. End F.
Module Type KT2. Lemma f : nat. Proof. exact 0. Qed. End KT2.
Module Type TS. Declare Module A : KT2. Declare Module R : S1. End TS.
Module Type T0. End T0.
Module A0. End A0.
Module Outer (Y : T0) : TS.
  Module A : PT0. #[bypass_check(guard)] Fixpoint g (n : nat) : nat := g n. Definition f := g 0. End A.
  Module R := F A.
End Outer.
Module O1 := Outer A0.
Definition main : nat := O1.R.q.
Print Assumptions main.
