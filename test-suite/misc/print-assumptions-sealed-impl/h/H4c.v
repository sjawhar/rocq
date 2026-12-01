Set Printing Fully Qualified.
Set Default Timeout 60.
Set Definitional UIP.
Unset Elimination Schemes.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Inductive seq (a : nat) : nat -> SProp := srefl : seq a a.
  Parameter w : seq 0 0.
End TH.
Module Outer (Y : T0) <: TH.
  Inductive seq (a : nat) : nat -> SProp := srefl : seq a a.
  Definition w : seq 0 0 := srefl 0.
End Outer.
Module O1 := Outer A.
Definition h4 : O1.seq 0 0 := O1.w.
Print Assumptions h4.
