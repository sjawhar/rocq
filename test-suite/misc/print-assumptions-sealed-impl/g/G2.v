Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TV.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
  Parameter v : nat.
End TV.
Module Outer (Y : T0) : TV.
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => g O
    | S m => S (f g m)
    end.
  Definition v : nat := f (fun _ => 1) 3.
End Outer.
Module O1 := Outer A.
Definition g2 : nat := O1.v.
Print Assumptions g2.
