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
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
  Definition v : nat := 0.
End Outer.
Module O1 := Outer A.
Definition q : nat := O1.v.
Print Assumptions q.
