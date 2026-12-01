Set Printing Fully Qualified.
Set Default Timeout 60.
#[global] Set Rewrite Rules.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Lemma s : nat.
  Proof. exact 0. Qed.
  Parameter v : nat.
End TH.
Module Outer (Y : T0) <: TH.
  Symbol s : nat.
  Definition v : nat := s.
End Outer.
Module O1 := Outer A.
Definition h7 : nat := O1.v.
Print Assumptions h7.
