(* Row F596 (s) of misc/statement_report_functor.sh, in the library
   T.O3_0626147: the shape O3_0626147 of the generated opaque set
   (gen_shapes.py --opaque), which reads no functor application: x0, in
   M1.Sub1.Sub0, rests by conversion on M1.Sub1.f0, a fixpoint whose guard
   check is bypassed, and is read at M3 : MT0 := M2.Sub1.Sub0 below the
   sealed alias M2 : MT1 := M1. The walk of M3 stops at M2.Sub1.Sub0, which
   the environment declares, where the reading holds the alias that
   strengthening M1.Sub1 into M2.Sub1 made of M1.Sub1.Sub0; the reading
   follows that alias to M1.Sub1.Sub0, as the reading that does not enter
   functor applications does, so the report names the flag on
   T.O3_0626147.M1.Sub1.f0 alone, as the base checker does, and not on
   M2.Sub1.f0, the second declaration that strengthening that alias would
   give. Print Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module Type MT1. Declare Module Sub1 : OT0S. End MT1.
Module M1 : MT1.
  Module Hid1.
    #[bypass_check(guard)] Fixpoint g1 (n : nat) : nat := g1 n.
    Definition h1 := g1 0.
  End Hid1.
  Module Sub1.
    #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
    Module Sub0.
      Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    End Sub0.
  End Sub1.
End M1.
Module M2 : MT1 := M1.
Module M3 : MT0 := M2.Sub1.Sub0.
Definition s := M3.x0.
Print Assumptions s.
