Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type KT2. Lemma f : nat. Proof. exact 0. Qed. End KT2.
Module Type TS. Declare Module Impl0 : KT2. Parameter g : nat. End TS.
Module Ms : TS.
  Module Impl0. Axiom f : nat. End Impl0.
  Module K := Impl0.
  Definition g : nat := K.f.
End Ms.
Definition q := Ms.g.
Print Assumptions q.
