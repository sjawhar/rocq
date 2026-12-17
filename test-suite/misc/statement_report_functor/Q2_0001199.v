(* Row F192 (s) of misc/statement_report_functor.sh, in the library
   T.Q2_0001199: the shape Q2_0001199 of the generated scope set
   (gen_shapes.py --scope), the declared-module control decl@beside:fix under
   a sealed identity application. x0, in Outer0's Sub0, rests by conversion
   on K0.f0, where K0 is declared in Outer0's body with the type KD0, whose
   f0 is G0.f0, a fixpoint whose guard check is bypassed; Outer0's type TS0
   redeclares K0 with an opaque f0. The term is read at M1 : TS0 := Id1 M0,
   M0 := Outer0 Zt: x0 was typed against K0's type KD0, which the walk reads
   in M0's body under M1's name, so the report names the flag on
   T.Q2_0001199.G0.f0, where Print Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Module Type Triv. End Triv.
Module Zt. End Zt.
Module Type KS0. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. End KS0.
Module G0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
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
