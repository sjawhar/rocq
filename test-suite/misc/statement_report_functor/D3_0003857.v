(* Row F633 (s) of misc/statement_report_functor.sh, generated with
   gen_shapes.py --declsub --depth 3: app before=1 seal=bottom after=3
   place=fbody target=sub syntax=with-mt stmt=x0 leaf=fix. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module In : IT. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module In. Definition y : nat := 0. End In.
  End Sub0.
End P0.
Module P : OT0S := P0.
Module Q1 := P.
Module Q2 := Q1.
Module Q3 := Q2.
Module Type DT0. Declare Module Sub : MT0. End DT0.
Module Type DT := DT0 with Module Sub := Q3.Sub0.
Module Type T0. End T0.
Module F (Y : T0).
  Declare Module D : DT.
End F.
Module A. End A.
Module R := F A.
Module B1 : MT0 := R.D.Sub.
Module M3 := B1.
Definition s := M3.x0.
Print Assumptions s.
