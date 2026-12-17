(* Row F600 (s) of misc/statement_report_functor.sh, in the library
   T.IdAlias: F596's shape with M3 : MT0 := Id0 M2.Sub1.Sub0, an identity
   application on M3's own path. The walk of M3 takes steps, so the reading
   strengthens the alias that strengthening M1.Sub1 into M2.Sub1 made of
   M1.Sub1.Sub0 as it holds it, with fix4's lines, although the walks of M2
   and M2.Sub1 take none. Print Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module Type MT1. Declare Module Sub1 : OT0S. End MT1.
Module Id0 (X0 : MT0) := X0.
Module M1 : MT1.
  Module Sub1.
    #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
    Module Sub0.
      Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    End Sub0.
  End Sub1.
End M1.
Module M2 : MT1 := M1.
Module M3 : MT0 := Id0 M2.Sub1.Sub0.
Definition s := M3.x0.
Print Assumptions s.
