(* Rows F163 (f163) to F165 (f165) of misc/statement_report_functor.sh, in
   the library T.Opq: three shapes of the generated opaque set (gen_shapes.py
   --opaque) whose term x0 rests by conversion on a fixpoint f0 whose guard
   check is bypassed, in a module the term was typed inside, and is read
   at a sealed module whose type OT0 gives f0 an opaque body, through a
   functor application on the way: F163 is O2_0004553, Ma2 : OT0 :=
   Ma1.Sub1 with Ma1 := Fa Ma0 and Sub1 := X1 in Fa's body; F164 is
   O2_0001681, Mb2 : MT1 := Mb1 with Mb1 := Fb Mb0; F165 is O2_0001881,
   Mc2 : OT0 := Id2 Mc1 with Mc1 := Gc Zt, Gc's body declaring f0 and x0.
   The application is only the route to the term: the reference to f0, named
   under the sealed module, names the f0 of the structure x0 was typed
   inside, so the report names the flag, where Print Assumptions is closed
   (pinned): it reads OT0's opaque f0. *)
Set Printing Fully Qualified.
Module Type OT0. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Parameter x0 : nat. End OT0.
Module Type MT1. Declare Module Sub1 : OT0. End MT1.

(* F163 *)
Module Fa (X1 : OT0). Module Sub1 := X1. End Fa.
Module Ma0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
End Ma0.
Module Ma1 := Fa Ma0.
Module Ma2 : OT0 := Ma1.Sub1.
Definition f163 := Ma2.x0.
Print Assumptions f163.

(* F164 *)
Module Fb (X1 : OT0). Module Sub1 := X1. End Fb.
Module Mb0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
End Mb0.
Module Mb1 := Fb Mb0.
Module Mb2 : MT1 := Mb1.
Definition f164 := Mb2.Sub1.x0.
Print Assumptions f164.

(* F165 *)
Module Type Triv. End Triv.
Module Zt. End Zt.
Module Gc (Y1 : Triv).
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
End Gc.
Module Id2 (X2 : OT0) := X2.
Module Mc1 := Gc Zt.
Module Mc2 : OT0 := Id2 Mc1.
Definition f165 := Mc2.x0.
Print Assumptions f165.
