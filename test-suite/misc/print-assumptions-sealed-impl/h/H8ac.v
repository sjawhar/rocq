Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Lemma u : nat.
  Proof. exact 0. Qed.
  Parameter v : nat.
End TH.
Module Outer (Y : T0) <: TH.
  #[bypass_check(universes)]
  Definition u : nat := 0.
  Definition v : nat := u.
End Outer.
Module O1 := Outer A.
Definition h8a : nat := O1.v.
Print Assumptions h8a.
Set Printing All Assumptions.
Print Assumptions h8a.
Unset Printing All Assumptions.
