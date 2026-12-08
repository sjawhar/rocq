(* Rows F624 (sf) and F625 (sc) of misc/statement_report_functor.sh: an
   identity application of a linked alias inside a declared module in a
   functor body, Module B1 : MT0 := Id R.D.Sub. Both sf (fix leaf) and sc
   (closed leaf) give the base checker's lines. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module InF : IT. Declare Module InC : IT. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module InF. Definition y : nat := (fun _ : f0 O = O => O) eq_refl. End InF.
    Module InC. Definition y : nat := 0. End InC.
  End Sub0.
End P0.
Module P : OT0S := P0.
Module Type DT. Module Sub := P.Sub0. End DT.
Module Type T0. End T0.
Module F (Y : T0).
  Declare Module D : DT.
End F.
Module A. End A.
Module R := F A.
Module Id (X : MT0) := X.
Module B1 : MT0 := Id R.D.Sub.
Module M3 := B1.
Definition sf := M3.InF.y.
Definition sc := M3.InC.y.
Print Assumptions sf.
Print Assumptions sc.
