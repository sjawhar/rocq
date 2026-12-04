Set Printing Fully Qualified.
Set Default Timeout 60.
Declare ML Module "coq-test-suite.elim_flag".
Unset Elimination Schemes.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Inductive K : Prop := kl : True -> K.
  Parameter w : K.
End TH.
Module Outer (Y : T0) <: TH.
  Unset Test Elimination Checking.
  Inductive K : Prop := kl : True -> K.
  Set Test Elimination Checking.
  Definition w : K := kl I.
End Outer.
Module O1 := Outer A.
Definition h9 : O1.K := O1.w.
Print Assumptions h9.
Set Printing All Assumptions.
Print Assumptions h9.
Unset Printing All Assumptions.
