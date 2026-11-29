(* Row F59 (f59) of misc/statement_report_functor.sh, in the library
   T.Cap: a sealed alias C59, under no application, of the submodule Sub of
   the application P, which F53's argument swap makes Za: P := Swap PA Za Zb
   is PA Zb Za, which is Swap Fst Zb Za, which is Fst Za Zb, which is Za. So
   C59.x is Za.Sub.x, which rests on the axiom ax of Gax's body, and the
   report names T.Cap.Za.Sub.ax. Print Assumptions joins the substitutions
   of the arguments (dispatch://BET-1707), reads Zb in place of Za, and says
   closed. *)
Set Printing Fully Qualified.
Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Type F2 (A : HT) (B : HT). Declare Module Sub : SubT. End F2.
Module Fst (A : HT) (B : HT) := A.
Module Swap (X : F2) (A : HT) (B : HT) := X B A.
Module PA := Swap Fst.
Module Gax (Y : HT) : HT. Module Sub. Axiom ax : nat. Definition x := ax. End Sub. End Gax.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Za := Gax Z0.
Module Zb : HT. Module Sub. Definition x := 0. End Sub. End Zb.
Module P := Swap PA Za Zb.
Module C59 : SubT := P.Sub.
Definition f59 := C59.x.
Print Assumptions f59.
