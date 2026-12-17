(* Row F169 (pe) of misc/statement_report_functor.sh, in the library
   T.SubK: F150's layout, where Ms.Sub's own constant k has the body 0 and
   the sealing type S0 gives it (fun _ => 0) ax; y in Ms.Sub names k, and the
   walk reads y at R.Sub := X in R := F Ms.Sub. y was typed inside Ms.Sub's
   implementation (rule 1), so the report is closed, where Print Assumptions
   names T.SubK.ax (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type S0. Definition k : nat := (fun _ : nat => 0) ax. Parameter y : nat. End S0.
Module Type TS. Declare Module Sub : S0. End TS.
Module Ms : TS.
  Module Sub. Definition k : nat := 0. Definition y : nat := k. End Sub.
End Ms.
Module Type FR. Declare Module Sub : S0. End FR.
Module F (X : S0) : FR. Module Sub := X. End F.
Module R := F Ms.Sub.
Definition pe := R.Sub.y.
Print Assumptions pe.
