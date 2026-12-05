(* Row F175 (s) of misc/statement_report_functor.sh, in the library
   T.O2_0007299: the shape O2_0007299 of the generated opaque set
   (gen_shapes.py --opaque): x0, in G1's body, rests by conversion on G1's
   f0, a fixpoint whose guard check is bypassed, which the sealing type OT0S
   proves with an opaque lemma; the term is read at M2 : OT0S := Id2 M1,
   M1 := G1 Zt. The report names the flag on T.O2_0007299.M1.f0, where Print
   Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module Type Triv. End Triv.
Module Zt. End Zt.
Module G1 (Y1 : Triv) : OT0S.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
  End Sub0.
End G1.
Module Id2 (X2 : OT0S) := X2.
Module M1 := G1 Zt.
Module M2 : OT0S := Id2 M1.
Definition s := M2.Sub0.x0.
Print Assumptions s.
