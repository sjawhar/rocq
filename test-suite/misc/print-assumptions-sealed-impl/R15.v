Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TP.
  Parameter boom : False.
End TP.
Module Outer (Y : T0) : TP.
  #[bypass_check(positivity)]
  Inductive Neg : Type := C : (Neg -> False) -> Neg.
  Definition app (x : Neg) : Neg -> False := match x with C h => h end.
  Definition self (x : Neg) : False := app x x.
  Definition boom : False := self (C self).
End Outer.
Module O1 := Outer A.
Definition q : nat := match O1.boom return nat with end.
Print Assumptions q.
