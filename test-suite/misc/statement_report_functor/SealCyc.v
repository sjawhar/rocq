(* Row V46 of misc/statement_report_functor.sh, forged by this test's
   forge.ml (shape self-identity): R := Id Z becomes R := Id R, so the
   fields of the sealed O : U, implemented by R, cannot be read. U's text
   writes Sub : US with c := 0, a body the kernel ties to no
   implementation of O. s reads O.Sub.c: past the cycle the reading has no
   implementation of O.Sub, and the text's body stands for none, so the
   report names O.Sub.c. *)
Inductive unit : Set := tt.
Module Type US. Parameter c : unit. End US.
Module Type U. Module Sub : US. Definition c := tt. End Sub. End U.
Module Z : U. Module Sub : US. Definition c := tt. End Sub. End Z.
Module Id (X : U) := X.
Module R : U := Id Z.
Module O : U := R.
Definition s := O.Sub.c.
