(* Row F168 (pd) of misc/statement_report_functor.sh, in the library
   T.NestApp: F152's shape inside a functor body. Outer's body declares
   R := F Y, whose sealing type FT gives c the body (fun _ => 0) ax while F's
   body gives it 0; Outer's type shows R. y was typed against R's public
   declaration: the report names T.NestApp.ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type OT. Declare Module R : FT. Parameter y : nat. End OT.
Module Outer (Y : T0) : OT. Module R := F Y. Definition y : nat := R.c. End Outer.
Module O1 := Outer A.
Definition pd := O1.y.
Print Assumptions pd.
