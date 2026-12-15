(* Row V28 of misc/statement_report_functor.sh, in the library
   T.SealStopIn, compiled with -noinit, which forge.ml of this directory
   (shape seal-stop) turns into a library coqc refuses to write:
   Rs := Id Rs. S62's shape with U's Sub written as a structure that holds
   the alias Inner : SC := X: the walk of Na's implementation stops, and
   the module that U's text declares stands for no implementation, nor
   does anything below it, so s := Na.Sub.Inner.c names the sealed
   parameter Na.Sub.Inner.c, and is neither closed through X.c nor names
   anything of X. *)
Inductive unit : Set := tt.
Module Type SC. Parameter c : unit. End SC.
Module Type IT. Declare Module Inner : SC. End IT.
Module Type UT. Declare Module Sub : IT. End UT.
Module X. Definition c := tt. End X.
Module Z. Module Sub. Module Inner. Definition c := tt. End Inner. End Sub. End Z.
Module Id (Y : UT) := Y.

(* seal-stop: forge.ml makes Rs := Id Rs. *)
Module Rs : UT := Id Z.
Module Type U. Module Sub. Module Inner : SC := X. End Sub. End U.
Module Na : U := Rs.
Definition s := Na.Sub.Inner.c.
