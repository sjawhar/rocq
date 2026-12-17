(* Rows F60 (f60) and F61 (f61) of misc/statement_report_functor.sh, in
   the library T.Eid: the field x of the submodule Sub of a sealed identity
   application of an application. F60: EB : HT := Id B, B := G Z0, whose
   body defines Sub.x as 0: closed, as Print Assumptions says. F61: the
   same with Bx := Gx Z0, whose body defines Sub.x from its axiom ax:
   T.Eid.EBx.Sub.ax, as Print Assumptions says. *)
Set Printing Fully Qualified.
Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Id (X : HT) := X.

Module G (Y : HT) : HT. Module Sub. Definition x := 0. End Sub. End G.
Module B := G Z0.
Module EB : HT := Id B.
Definition f60 := EB.Sub.x.
Print Assumptions f60.

Module Gx (Y : HT) : HT. Module Sub. Axiom ax : nat. Definition x := ax. End Sub. End Gx.
Module Bx := Gx Z0.
Module EBx : HT := Id Bx.
Definition f61 := EBx.Sub.x.
Print Assumptions f61.
