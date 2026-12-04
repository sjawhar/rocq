Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TM.
  Definition x : nat := 0.
  Parameter y : nat.
End TM.
Module Outer (Y : T0) : TM.
  #[bypass_check(guard)]
  Fixpoint z (n : nat) {struct n} : nat :=
    match n with
    | O => O
    | S _ => z O
    end.
  Definition x : nat := z 1.
  Definition y : nat := x.
End Outer.
Module O1 := Outer A.
Definition q : nat := O1.y.
Print Assumptions q.
