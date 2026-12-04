Set Printing Fully Qualified.
Set Default Timeout 60.
Declare ML Module "coq-test-suite.elim_flag".
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Lemma e : nat.
  Proof. exact 0. Qed.
  Parameter v : nat.
End TH.
Module Outer (Y : T0) <: TH.
  Unset Test Elimination Checking.
  Definition e : nat := 0.
  Set Test Elimination Checking.
  Definition v : nat := e.
End Outer.
Module O1 := Outer A.
Definition h1 : nat := O1.v.
Print Assumptions h1.
Set Printing All Assumptions.
Print Assumptions h1.
Unset Printing All Assumptions.
