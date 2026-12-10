(* Row F597 (s) of misc/statement_report_functor.sh, in the library
   T.O3_0235075: the shape O3_0235075 of the generated opaque set
   (gen_shapes.py --opaque), which reads no functor application: x0, in
   M1.Sub1, rests by conversion on M1.Sub1.f0, a fixpoint whose guard
   check is bypassed, and is read at M3 : OT0 := M2.Sub1 below the alias
   M2 := M1. The walk of M3 stops at M2.Sub1, where the reading holds the
   alias that strengthening M1 into M2 made of M1.Sub1; the reading follows
   that alias to M1.Sub1 and strengthens it into M3, as the reading that
   does not enter functor applications does, so the report names the flag
   on T.O3_0235075.M3.f0 alone, as the base checker does, and not on
   M1.Sub1.f0, which strengthening that alias would name. Print
   Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type OT0. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Parameter x0 : nat. End OT0.
Module Type MT1. Declare Module Sub1 : OT0. End MT1.
Module M1 : MT1.
  Module Sub1.
    #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
  End Sub1.
End M1.
Module M2 := M1.
Module M3 : OT0 := M2.Sub1.
Definition s := M3.x0.
Print Assumptions s.
