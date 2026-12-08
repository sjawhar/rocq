(* Row F623 (s) of misc/statement_report_functor.sh, generated with
   gen_shapes.py --declsub --depth 2: app before=0 seal=top after=2
   place=fbody target=struct syntax=with-mt stmt=In.In2.y leaf=fix. *)
Set Printing Fully Qualified.
Module Type IT2. Parameter y : nat. End IT2.
Module Type IT. Parameter y : nat. Declare Module In2 : IT2. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module In : IT. End MT0.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module In. Definition y : nat := 0. Module In2. Definition y : nat := (fun _ : f0 O = O => O) eq_refl. End In2. End In.
  End Sub0.
End P0.
Module Q1 := P0.
Module Q2 := Q1.
Module Type DT0. Declare Module Sub : MT0. End DT0.
Module Type DT := DT0 with Module Sub := Q2.Sub0.
Module Type T0. End T0.
Module F (Y : T0).
  Declare Module D : DT.
End F.
Module A. End A.
Module R := F A.
Module M3 : MT0 := R.D.Sub.
Definition s := M3.In.In2.y.
Print Assumptions s.
