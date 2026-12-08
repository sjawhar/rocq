(* Row F621 (s) of misc/statement_report_functor.sh, generated with
   gen_shapes.py --declsub --depth 2: app before=1 seal=bottom after=0
   place=fbody target=sub syntax=alias stmt=In.In2.In3.y leaf=fix. *)
Set Printing Fully Qualified.
Module Type IT3. Parameter y : nat. End IT3.
Module Type IT2. Parameter y : nat. Declare Module In3 : IT3. End IT2.
Module Type IT. Parameter y : nat. Declare Module In2 : IT2. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module In : IT. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module In. Definition y : nat := 0. Module In2. Definition y : nat := 0. Module In3. Definition y : nat := (fun _ : f0 O = O => O) eq_refl. End In3. End In2. End In.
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
Module B1 : MT0 := R.D.Sub.
Module M3 := B1.
Definition s := M3.In.In2.In3.y.
Print Assumptions s.
