Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TU.
  Lemma u : nat.
  Proof. exact 0. Qed.
  Parameter v : nat.
End TU.
Module Outer (Y : T0) : TU.
  #[bypass_check(universes)]
  Definition u : nat := 0.
  Definition v : nat := u.
End Outer.
Module O1 := Outer A.
Definition q : nat := O1.v.
Print Assumptions q.
