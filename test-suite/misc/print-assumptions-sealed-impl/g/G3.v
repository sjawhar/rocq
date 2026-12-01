Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TU.
  Lemma u : nat.
  Proof. exact 0. Qed.
  Parameter boom : u = 1.
End TU.
Module Outer (Y : T0) : TU.
  #[bypass_check(universes)]
  Definition u : nat := 1.
  Definition boom : u = 1 := eq_refl.
End Outer.
Module O1 := Outer A.
Definition g3 : O1.u = 1 := O1.boom.
Print Assumptions g3.
