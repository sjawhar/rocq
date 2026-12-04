Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TF.
  Lemma f : nat -> nat.
  Proof. exact (fun n => n). Qed.
  Parameter v : nat.
End TF.
Module Outer (Y : T0) : TF.
  Axiom ax : nat -> nat.
  Lemma f : nat -> nat.
  Proof. exact ax. Qed.
  Definition v : nat := f 0.
End Outer.
Module O1 := Outer A.
Definition g10 : nat := O1.v.
Print Assumptions g10.
