(* Row F206 (s) of misc/statement_report_functor.sh, in the library
   T.ArgDecl. As F204 (ArgSeal.v), but the argument A is a declared module,
   Declare Module A : ST. A reference F's body makes through its parameter
   X : PT, read where R : RT := F A names A, takes the argument A's own
   declaration, its type ST, whose x0 rests on the axiom ax, so the report
   names T.ArgDecl.ax, as Print Assumptions does; the parameter's type PT,
   whose x0 := 0 is closed, is not read. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type PT. Definition x0 : nat := 0. End PT.
Module Type ST. Definition x0 : nat := (fun _ : nat => 0) ax. End ST.
Module Type RT. Parameter y : nat. End RT.
Declare Module A : ST.
Module F (X : PT).
  Definition y : nat := X.x0.
End F.
Module R : RT := F A.
Definition s := R.y.
Print Assumptions s.
