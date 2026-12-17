(* Row F204 (s) of misc/statement_report_functor.sh, in the library
   T.ArgSeal. A reference a functor's body makes through its parameter reads
   the argument's own public declaration, not the parameter's type. F (X :
   PT), whose body reads X.x0, is applied as R : RT := F A to A : ST; PT's
   x0 := 0 and ST's x0 := (fun _ : nat => 0) ax, convertible to 0, so A fits
   PT, and RT hides y so the report reads R's implementation. The report
   reads A's own seal ST, whose x0 rests on the axiom ax, and names
   T.ArgSeal.ax, as Print Assumptions does; the parameter's type PT, whose
   x0 := 0 is closed, is not read. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type PT. Definition x0 : nat := 0. End PT.
Module Type ST. Definition x0 : nat := (fun _ : nat => 0) ax. End ST.
Module Type RT. Parameter y : nat. End RT.
Module A : ST.
  Definition x0 : nat := (fun _ : nat => 0) ax.
End A.
Module F (X : PT).
  Definition y : nat := X.x0.
End F.
Module R : RT := F A.
Definition s := R.y.
Print Assumptions s.
