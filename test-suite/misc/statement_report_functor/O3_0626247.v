(* Row F598 (s) of misc/statement_report_functor.sh, in the library
   T.O3_0626247: the shape O3_0626247 of the generated opaque set
   (gen_shapes.py --opaque), F596's shape with the identity application
   M2 : MT1 := Id2 M1 in place of the sealed alias. The walk of M3 reads
   that application, so the reading strengthens into M3 the alias that
   strengthening M1.Sub1 into M2.Sub1 made of M1.Sub1.Sub0, as it holds it,
   and does not follow it: the report names the flag on
   T.O3_0626247.M1.Sub1.f0 and on T.O3_0626247.M2.Sub1.f0, more than the
   base checker, which names the first alone. Print Assumptions is closed
   (pinned). *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module Type MT1. Declare Module Sub1 : OT0S. End MT1.
Module Id2 (X2 : MT1) := X2.
Module M1 : MT1.
  Axiom ax1 : nat.
  Inductive I1 : Set := c1 : (fun _ : nat => nat) ax1 -> I1.
  Module Sub1.
    #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
    Module Sub0.
      Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    End Sub0.
  End Sub1.
End M1.
Module M2 : MT1 := Id2 M1.
Module M3 : MT0 := M2.Sub1.Sub0.
Definition s := M3.x0.
Print Assumptions s.
