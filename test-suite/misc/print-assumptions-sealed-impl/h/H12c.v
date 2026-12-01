Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Parameter v : nat.
End TH.
Module Outer (Y : T0) <: TH.
  Axiom e : False.
  Definition v : nat := match e return nat with end.
End Outer.
Module O1 := Outer A.
Definition h12 : nat := O1.v.
Print Assumptions h12.
