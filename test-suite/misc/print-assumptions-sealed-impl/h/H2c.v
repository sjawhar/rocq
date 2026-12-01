Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module A. End A.
Module Type TH.
  Lemma k : True.
  Proof. exact I. Qed.
  Parameter v : True.
End TH.
Module Outer (Y : T0) <: TH.
  Set Skip Qed Typecheck.
  Lemma k : True.
  Proof. exact_no_check I. Qed.
  Unset Skip Qed Typecheck.
  Definition v : True := k.
End Outer.
Module O1 := Outer A.
Definition h2 : True := O1.v.
Print Assumptions h2.
