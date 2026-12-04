Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Parameter v : Set.
End TH.
Module Outer (Y : T0) <: TH.
  Definition v : Set := forall A : Set, A -> A.
End Outer.
Module O1 := Outer A.
Definition h11 : Set := O1.v.
Print Assumptions h11.
Set Printing All Assumptions.
Print Assumptions h11.
Unset Printing All Assumptions.
