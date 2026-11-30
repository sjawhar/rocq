(* Row F98 (fo) of misc/statement_report_functor.sh, in the library
   T.PLocal: a functor DF declared with no body inside the body of the
   functor Fo, whose type reads Fo's parameter X, applied under a seal
   outside it (Ro : T1 := Ao.DF Mb, Ao := Fo Ma). The report names
   T.PLocal.Ro.p and T.PLocal.Ma.ax, as Print Assumptions does: X stands for
   Ma in Ao. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Ma. Axiom ax : nat. Definition x := ax + 0. End Ma.
Module Mb. Definition x := 0. End Mb.
Module Fo (X : T0).
  Module Type FY (Y : T0). Parameter p : (fun _ : nat => nat) X.x. End FY.
  Declare Module DF : FY.
End Fo.
Module Ao := Fo Ma.
Module Ro : T1 := Ao.DF Mb.
Definition fo := Ro.p.
Print Assumptions fo.
