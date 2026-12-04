Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TX.
  Lemma x : nat.
  Proof. exact 0. Qed.
  Parameter y : nat.
End TX.
Module Outer (Y : T0) : TX.
  Axiom ax : nat.
  Definition x : nat := ax.
  Definition y : nat := x.
End Outer.
Module O1 := Outer A.
Definition q : nat := O1.y.
Print Assumptions q.
