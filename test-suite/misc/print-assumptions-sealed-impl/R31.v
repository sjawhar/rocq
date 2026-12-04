Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module Type FT (X : T0). Parameter q : nat. End FT.
Module Type TS.
  Lemma f : nat -> nat -> nat. Proof. exact (fun _ _ => O). Qed.
  Declare Module F : FT.
End TS.
Module Ms : TS.
  #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  Module F (X : T0). Definition q := (fun _ : nat -> nat -> nat => 0) f. End F.
End Ms.
Module A. End A.
Module R := Ms.F Ms.
Definition f115 := R.q.
Print Assumptions f115.
