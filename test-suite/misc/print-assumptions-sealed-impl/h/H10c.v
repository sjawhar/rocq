Set Printing Fully Qualified.
Set Default Timeout 60.
Unset Elimination Schemes.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Inductive seq2 (a : nat) : nat -> Prop := r2 : seq2 a a.
  Parameter w : seq2 0 0.
End TH.
Module Outer (Y : T0) <: TH.
  Inductive seq2 (a : nat) : nat -> Prop := r2 : seq2 a a.
  Definition w : seq2 0 0 := r2 0.
End Outer.
Module O1 := Outer A.
Definition h10 : O1.seq2 0 0 := O1.w.
Print Assumptions h10.
Set Printing All Assumptions.
Print Assumptions h10.
Unset Printing All Assumptions.
