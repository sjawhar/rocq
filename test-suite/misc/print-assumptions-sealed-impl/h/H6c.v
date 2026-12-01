Set Printing Fully Qualified.
Set Default Timeout 60.
Declare ML Module "coq-test-suite.elim_flag".
Unset Elimination Schemes.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Inductive J : Type := jl : nat -> J | jr : bool -> J.
  Parameter w : J.
End TH.
Module Outer (Y : T0) <: TH.
  Unset Test Elimination Checking.
  Inductive J : Type := jl : nat -> J | jr : bool -> J.
  Set Test Elimination Checking.
  Definition w : J := jl 0.
End Outer.
Module O1 := Outer A.
Definition h6 : O1.J := O1.w.
Print Assumptions h6.
Set Printing All Assumptions.
Print Assumptions h6.
Unset Printing All Assumptions.
