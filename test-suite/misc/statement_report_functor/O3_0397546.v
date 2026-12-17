(* Row F191 (s) of misc/statement_report_functor.sh, in the library
   T.O3_0397546: the shape O3_0397546 of the generated opaque set
   (gen_shapes.py --opaque): x0, in M2.M0.Sub0, rests by conversion on
   M2.M0.f0, a fixpoint whose guard check is bypassed, which M0's type OT0S
   proves with an opaque lemma; the term is read at
   M3 : MT2 := Id3 M2, through M3.Sub2.Sub1.Sub0 with M2.Sub2 := F1 M0 and
   Sub1 := X1 in F1's body, and the closure names f0 M3.M0.f0. x0 was
   typed inside M0, so the report names the flag on T.O3_0397546.M3.M0.f0,
   where Print Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module Type MT1. Declare Module Sub1 : OT0S. End MT1.
Module F1 (X1 : OT0S).
  Module Sub1 := X1.
End F1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module Id3 (X3 : MT2) := X3.
Module M2 : MT2.
  Module M0 : OT0S.
    #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
    Module Sub0.
      Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    End Sub0.
  End M0.
  Module Sub2 := F1 M0.
End M2.
Module M3 : MT2 := Id3 M2.
Definition s := M3.Sub2.Sub1.Sub0.x0.
Print Assumptions s.
