(* Row F197 (pm) of misc/statement_report_functor.sh, in the library
   T.ImplSeal: x0 in the plain sealed Ms reads I.f0 in its declaration in
   scope, the type IT2 of I := Impl A with Impl sealed by IT2, whose
   f0 := g0 and whose g0 rests on ax, while Impl's body gives g0 the body 0.
   g0, read as a reference of x0, takes IT2's declaration too: the report
   names T.ImplSeal.ax, where Print Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type IT2. Definition g0 : nat := (fun _ : nat => 0) ax. Definition f0 : nat := g0. End IT2.
Module Impl (Y : T0) : IT2. Definition g0 : nat := 0. Definition f0 : nat := g0. End Impl.
Module Type IT. Parameter f0 : nat. End IT.
Module Type TS. Declare Module I : IT. Parameter x0 : nat. End TS.
Module Ms : TS.
  Module I := Impl A.
  Definition x0 : nat := I.f0.
End Ms.
Definition pm := Ms.x0.
Print Assumptions pm.
