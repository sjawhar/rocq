(* Row V11 of misc/statement_report_functor.sh, in the library
   T.ClassProbe: fourteen statements over aliases, sealed or not, of P0.Sub0,
   of the sealed P.Sub0 and of the declared modules D.Sub and D2.Sub, whose
   types write Sub := P.Sub0 and Sub := P0.Sub0; no closure reads a functor
   application, and each statement rests on P0.f0, a fixpoint whose guard
   check is bypassed. s2 (M3.In.y, M3 : MT0 := D.Sub) and s9 (M8.In.y,
   M8 : MT0 := D2.Sub) reach the no-body walks of D.Sub and D2.Sub.
   The walks of M3.In and M8.In both answer module P0.Sub0.In.
   Each statement alone, all fourteen in order and in reverse, give the base
   checker's lines: the flag on T.ClassProbe.P0.f0 and no axiom. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module In : IT. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module In. Definition y : nat := (fun _ : f0 O = O => O) eq_refl. End In.
  End Sub0.
End P0.
Module P : OT0S := P0.
Module Type DT. Module Sub := P.Sub0. End DT.
Declare Module D : DT.
Module Type DT2. Module Sub := P0.Sub0. End DT2.
Declare Module D2 : DT2.
Module M3 : MT0 := D.Sub.
Module M4 : IT := D.Sub.In.
Module M5 : MT0 := P0.Sub0.
Module M6 : MT0 := P.Sub0.
Module M7 := D.Sub.
Module M8 : MT0 := D2.Sub.
Module M9 : IT := M5.In.
Module M10 := M5.
Definition s1 := M3.x0.
Definition s2 := M3.In.y.
Definition s3 := M4.y.
Definition s4 := D.Sub.In.y.
Definition s5 := D.Sub.x0.
Definition s6 := M5.In.y.
Definition s7 := M6.In.y.
Definition s8 := M7.In.y.
Definition s9 := M8.In.y.
Definition s10 := M8.x0.
Definition s11 := D2.Sub.In.y.
Definition s12 := M9.y.
Definition s13 := M10.In.y.
Definition s14 := M6.x0.
