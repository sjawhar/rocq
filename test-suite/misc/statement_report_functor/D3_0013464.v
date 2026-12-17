(* Row F610 (s) of misc/statement_report_functor.sh, generated with
   gen_shapes.py --declsub --depth 3: app before=3 seal=bottom after=2
   place=fbody target=sub syntax=with-mt stmt=In.In2.In3.y leaf=closed.
   It puts the declared module in a functor body and reaches the closed
   In.In2.In3.y through Mod_impl.alias_target_at. *)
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
    Module In. Definition y : nat := 0. Module In2. Definition y : nat := 0. Module In3. Definition y : nat := 0. End In3. End In2. End In.
  End Sub0.
End P0.
Module P : OT0S := P0.
Module Q1 := P.
Module Q2 := Q1.
Module Type DT0. Declare Module Sub : MT0. End DT0.
Module Type DT := DT0 with Module Sub := Q2.Sub0.
Module Type T0. End T0.
Module F (Y : T0).
  Declare Module D : DT.
End F.
Module A. End A.
Module R := F A.
Module B1 : MT0 := R.D.Sub.
Module B2 := B1.
Module B3 := B2.
Module M3 := B3.
Definition s := M3.In.In2.In3.y.
Print Assumptions s.
