(* Rows F126 (f9) and F127 (f9b) of misc/statement_report_functor.sh, in
   the library T.PIn: a constant of the module whose implementation is read,
   through the sealed alias C9 of the module Sub of the application
   R9 := F9 M9, whose type TZ defines z as 0 while Sub's implementation of z
   reads the axiom hax (F126), and the same one module below, z in Sub.Inner,
   whose declared type TI defines it (F127). Inside the module being read the
   implementation view stays
   (dispatch://BET-1404/comment/dd990b07-7daf-44ea-943c-acb07d8d0245), so y
   reads z's implementation, in Sub and in a module below it: the report
   names T.PIn.R9.Sub.hax and T.PIn.R9b.Sub.Inner.hax, where Print
   Assumptions is closed. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module M9. Definition x := 0. End M9.
Module Type TZ. Definition z : nat := 0. Parameter y : nat. End TZ.
Module F9 (A : T0). Module Sub. Axiom hax : nat. Definition z := (fun _ : nat => 0) hax. Definition y := z. End Sub. End F9.
Module R9 := F9 M9.
Module C9 : TZ := R9.Sub.
Definition f9 := C9.y.
Print Assumptions f9.
Module Type TI. Definition z : nat := 0. End TI.
Module Type TZ2. Declare Module Inner : TI. Parameter y : nat. End TZ2.
Module F9b (A : T0). Module Sub. Module Inner. Axiom hax : nat. Definition z := (fun _ : nat => 0) hax. End Inner. Definition y := Inner.z. End Sub. End F9b.
Module R9b := F9b M9.
Module C9b : TZ2 := R9b.Sub.
Definition f9b := C9b.y.
Print Assumptions f9b.
