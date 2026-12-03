(* Rows F107 (f107) to F110 (f110) of misc/statement_report_functor.sh, in
   the library T.AlSrc: a module read through an alias or an identity
   application whose source lies under a functor application, over PBody.v's
   argument Mm, sealed by TM, which gives x the definition 0, while Mm's
   implementation of x reads the axiom ax. A term of the functor's body
   rests on Mm.x as Mm's public declaration gives it: the report is closed
   on each. F107: C5 : T0 := R5.Sub, where Sub := A in F5's body, so that
   the alias leads to the argument Mm itself; Print Assumptions reads Mm's
   implementation there, under C5, and names T.AlSrc.C5.ax: F107 is in
   F51's class, an alias under no application whose source the environment
   holds with a definition (the architect,
   dispatch://BET-1404/comment/acee5f77-fb23-4963-914c-b9f012fb9c13). F108:
   C6 : TY := R6.Sub, Sub a structure of F6's body whose y is A.x; F109:
   C7 : TY := Id6 R6.Sub; F110: C8 : TY := R8.Sub, with F8 sealed. On F108
   to F110 Print Assumptions is closed too. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type TM. Definition x : nat := 0. End TM.
Module Mm : TM. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End Mm.

Module F5 (A : T0). Module Sub := A. End F5.
Module R5 := F5 Mm.
Module C5 : T0 := R5.Sub.
Definition f107 := C5.x.
Print Assumptions f107.

Module Type TY. Parameter y : nat. End TY.
Module F6 (A : T0). Module Sub. Definition y := A.x. End Sub. End F6.
Module R6 := F6 Mm.
Module C6 : TY := R6.Sub.
Definition f108 := C6.y.
Print Assumptions f108.

Module Id6 (X : TY) := X.
Module C7 : TY := Id6 R6.Sub.
Definition f109 := C7.y.
Print Assumptions f109.

Module Type TSub. Declare Module Sub : TY. End TSub.
Module F8 (A : T0) : TSub. Module Sub. Definition y := A.x. End Sub. End F8.
Module R8 := F8 Mm.
Module C8 : TY := R8.Sub.
Definition f110 := C8.y.
Print Assumptions f110.
