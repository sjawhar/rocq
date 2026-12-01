(* Row F207 (s) of misc/statement_report_functor.sh, in the library
   T.ArgHid. As F204 (ArgSeal.v), but the sealed argument A : ST lies in the
   module M : MT, whose type hides A and R behind the parameter r. The
   reference F's body makes through its parameter X : PT is read, where the
   application names A, by the in-scope reading of A down M's
   implementation (M.A is hidden from the environment): A's own seal ST,
   whose x0 rests on the axiom ax. The report names T.ArgHid.ax, as Print
   Assumptions does; the parameter's type PT, whose x0 := 0 is closed, is
   not read. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type PT. Definition x0 : nat := 0. End PT.
Module Type ST. Definition x0 : nat := (fun _ : nat => 0) ax. End ST.
Module F (X : PT).
  Definition y : nat := X.x0.
End F.
Module Type MT. Parameter r : nat. End MT.
Module M : MT.
  Module A : ST.
    Definition x0 : nat := (fun _ : nat => 0) ax.
  End A.
  Module R := F A.
  Definition r : nat := R.y.
End M.
Definition s := M.r.
Print Assumptions s.
