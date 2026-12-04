Set Printing Fully Qualified.
Set Default Timeout 60.
Unset Elimination Schemes.
Module Type T0. End T0.
Module A. End A.
Module Type TI.
  Inductive I : Type := C : nat -> I.
  Parameter w : I.
End TI.
Module Outer (Y : T0) : TI.
  #[bypass_check(positivity)]
  Inductive I : Type := C : nat -> I.
  Definition w : I := C 0.
End Outer.
Module O1 := Outer A.
Definition g4 : O1.I := O1.w.
Print Assumptions g4.
