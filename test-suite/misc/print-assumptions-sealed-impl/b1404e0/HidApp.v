(* Row F199 (ph) of misc/statement_report_functor.sh, in the library
   T.HidApp: F152's shape (AppIn.v) with M's type hiding R. y in M was typed
   against R := F A as F's declared result type FT gives it, whose c rests
   on ax, while F's body gives c the body 0; M's type holds no R, so the
   environment holds no M.R.c. The report names T.HidApp.ax, where Print
   Assumptions reads F's body and is closed (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type MS. Parameter y : nat. End MS.
Module M : MS. Module R := F A. Definition y : nat := R.c. End M.
Definition ph := M.y.
Print Assumptions ph.
