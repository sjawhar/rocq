(* Row F166 (pa) of misc/statement_report_functor.sh, in the library
   T.AlApp: a plain sealed module M declares R := F A, whose result type FT0
   gives c the body 0, and the alias Sub := R; M's type shows Sub with FTA's
   c := (fun _ => 0) ax. y names R's c through the alias, so it was typed
   against Sub's declaration in scope in M's implementation, R's type FT0:
   the report is closed, where Print Assumptions names T.AlApp.ax
   (pinned). M's type is a seal that encloses y, which is not in scope for
   it (dispatch://BET-1404/comment/41166c5d-a03a-4e91-a972-d16601cc18a4). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT0. Definition c : nat := 0. End FT0.
Module F (X : T0) : FT0. Definition c : nat := 0. End F.
Module Type FTA. Definition c : nat := (fun _ : nat => 0) ax. End FTA.
Module Type MSS. Declare Module Sub : FTA. Parameter y : nat. End MSS.
Module M : MSS. Module R := F A. Module Sub := R. Definition y : nat := Sub.c. End M.
Definition pa := M.y.
Print Assumptions pa.
