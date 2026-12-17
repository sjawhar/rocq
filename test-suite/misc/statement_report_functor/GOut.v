(* Row F196 (pg) of misc/statement_report_functor.sh, in the library
   T.GOut: x0 in the plain sealed Ms reads I.f0 in its declaration in scope,
   the type of I := Impl A, where f0 := G.h; G is a plain sealed module
   outside Ms whose type GT gives h a body that rests on ax, while G's
   implementation gives it 0. G.h, read as a reference of x0, takes its
   public declaration, GT's: the report names T.GOut.ax, as Print
   Assumptions does. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type GT. Definition h : nat := (fun _ : nat => 0) ax. End GT.
Module G : GT. Definition h : nat := 0. End G.
Module Impl (Y : T0). Definition f0 : nat := G.h. End Impl.
Module Type IT. Parameter f0 : nat. End IT.
Module Type TS. Declare Module I : IT. Parameter x0 : nat. End TS.
Module Ms : TS.
  Module I := Impl A.
  Definition x0 : nat := I.f0.
End Ms.
Definition pg := Ms.x0.
Print Assumptions pg.
