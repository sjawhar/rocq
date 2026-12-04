Set Printing Fully Qualified.
Set Default Timeout 60.
Unset Elimination Schemes.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Inductive I : Type := C : nat -> I.
  Parameter w : I.
End TH.
Module Outer (Y : T0) <: TH.
  #[bypass_check(universes)]
  Inductive I : Type := C : nat -> I.
  Definition w : I := C 0.
End Outer.
Module O1 := Outer A.
Definition h3 : O1.I := O1.w.
Print Assumptions h3.
