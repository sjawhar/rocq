(* Rows V33 to V36 of misc/statement_report_functor.sh, in the library
   T.SealStopId, compiled with -noinit, which forge.ml of this directory
   (shape seal-stop) turns into a library coqc refuses to write:
   Rs := Id Rs. S62's and V28's shapes where Na is an ascribed identity
   application of Rs, Na : U := Id Rs, so the reading of Na's own link stops
   with Rs's walk and goes down to Na.Sub, where the environment's entry is
   U's text, so s names Na.Sub.c and si names Na.Sub2.Inner.c, the sealed
   parameters past the stop. The report keeps one name per declaration, so
   s2 and si2, which also use the axiom X.c, name both: the text's aliases
   Sub : SC := X and Sub2.Inner : SC := X stand for no implementation, and
   a reading that followed them would take Na.Sub.c for X.c and name one. *)
Inductive unit : Set := tt.
Inductive pair : Set := mk (a b : unit).
Module Type SC. Parameter c : unit. End SC.
Module X. Axiom c : unit. End X.
Module Type U.
  Module Sub : SC := X.
  Module Sub2. Module Inner : SC := X. End Sub2.
End U.
Module Z. Module Sub := X. Module Sub2. Module Inner := X. End Sub2. End Z.
Module Id (A : U) := A.

(* seal-stop: forge.ml makes Rs := Id Rs. *)
Module Rs := Id Z.
Module Na : U := Id Rs.
Definition s := Na.Sub.c.
Definition si := Na.Sub2.Inner.c.
Definition s2 := mk Na.Sub.c X.c.
Definition si2 := mk Na.Sub2.Inner.c X.c.
