(* Row F167 (pf) of misc/statement_report_functor.sh, in the library
   T.IdIn: in Outer's body, Mi := Id N for the body's own N, whose c is 0;
   Outer's type shows Mi with TN's c := (fun _ => 0) ax. y in Outer's body
   names Mi.c, which the identity application makes N's c: the term was
   typed inside N's implementation (rule 1), so the report is closed, where
   Print Assumptions names T.IdIn.ax (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type TN. Definition c : nat := (fun _ : nat => 0) ax. End TN.
Module Id (X : TN) := X.
Module Type OT. Declare Module Mi : TN. Parameter y : nat. End OT.
Module Outer (Y : T0) : OT.
  Module N. Definition c : nat := 0. End N.
  Module Mi := Id N.
  Definition y : nat := Mi.c.
End Outer.
Module O1 := Outer A.
Definition pf := O1.y.
Print Assumptions pf.
