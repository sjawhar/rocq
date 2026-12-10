(* Rows F62 (f62) and F63 (f63) of misc/statement_report_functor.sh, in
   the library T.Deep: a sealed alias, under no application, of a module
   that lies below a module the walk answers with another one. F62:
   C62 : S := M22.X, where M22 := M21 and M21 := F21 Z0, whose body
   defines X.x from its axiom ax: the report names T.Deep.M21.X.ax. F63:
   C63 : S := P.Sub.Deep, where P := Swap PA Za Zb is Za := Gax H0, as in
   Cap.v, one module deeper: Gax's body defines Sub.Deep.x from its axiom
   ax, and the report names T.Deep.Za.Sub.Deep.ax, as F59 names
   T.Cap.Za.Sub.ax. Print Assumptions names T.Deep.C62.ax on F62 and is
   closed on F63, as on F59. *)
Set Printing Fully Qualified.
Module Type S. Parameter x : nat. End S.
Module Type TX. Declare Module X : S. End TX.
Module Z0 : S. Definition x := 0. End Z0.
Module F21 (Y : S) : TX. Module X. Axiom ax : nat. Definition x := ax. End X. End F21.
Module M21 := F21 Z0.
Module M22 := M21.
Module C62 : S := M22.X.
Definition f62 := C62.x.
Print Assumptions f62.

Module Type DeepT. Declare Module Deep : S. End DeepT.
Module Type HT. Declare Module Sub : DeepT. End HT.
Module Type F2 (A : HT) (B : HT). Declare Module Sub : DeepT. End F2.
Module Fst (A : HT) (B : HT) := A.
Module Swap (X : F2) (A : HT) (B : HT) := X B A.
Module PA := Swap Fst.
Module Gax (Y : HT) : HT.
  Module Sub. Module Deep. Axiom ax : nat. Definition x := ax. End Deep. End Sub.
End Gax.
Module H0 : HT. Module Sub. Module Deep. Definition x := 0. End Deep. End Sub. End H0.
Module Za := Gax H0.
Module Zb : HT. Module Sub. Module Deep. Definition x := 0. End Deep. End Sub. End Zb.
Module P := Swap PA Za Zb.
Module C63 : S := P.Sub.Deep.
Definition f63 := C63.x.
Print Assumptions f63.
