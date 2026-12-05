(* Row F193 (s) of misc/statement_report_functor.sh, in the library
   T.Q2_0001200: the shape Q2_0001200 of the generated scope set, F192's
   with the leaf ax (decl@beside:ax): G0.f0 rests on the axiom ax0 of False
   behind TS0's opaque f0. The report names T.Q2_0001200.G0.ax0, where Print
   Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type Triv. End Triv.
Module Zt. End Zt.
Module Type KS0. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. End KS0.
Module G0.
  Axiom ax0 : False.
  Definition f0 (n : nat) : nat := match n with O => O | S _ => match ax0 with end end.
End G0.
Module Type KD0. Definition f0 : nat -> nat := G0.f0. End KD0.
Module Type TB0. Parameter x0 : nat. End TB0.
Module Type TS0. Declare Module K0 : KS0. Declare Module Sub0 : TB0. End TS0.
Module Outer0 (Y0 : Triv) : TS0.
  Declare Module K0 : KD0.
  Module Sub0.
    Definition x0 : nat := (fun _ : K0.f0 O = O => O) eq_refl.
  End Sub0.
End Outer0.
Module Id1 (X1 : TS0) := X1.
Module M0 := Outer0 Zt.
Module M1 : TS0 := Id1 M0.
Definition s := M1.Sub0.x0.
Print Assumptions s.
