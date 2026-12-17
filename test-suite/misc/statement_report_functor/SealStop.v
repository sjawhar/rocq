(* Row S62 of misc/statement_report_functor.sh, in the library T.SealStop,
   compiled with -noinit, which forge.ml of this directory (shape seal-stop)
   turns into a library coqc refuses to write: Rs := Id Rs. The sealed
   Na : U is implemented by Rs, so the walk of Na's implementation stops,
   while U's text gives Sub as an alias of X with a type, which ties Na's
   Sub to X in nothing the kernel records: s62 must name the sealed
   parameter Na.Sub.c, and neither be closed through X's c nor name
   anything of X. *)
Inductive unit : Set := tt.
Module Type SC. Parameter c : unit. End SC.
Module Type UT. Declare Module Sub : SC. End UT.
Module X. Definition c := tt. End X.
Module Z. Module Sub. Definition c := tt. End Sub. End Z.
Module Id (Y : UT) := Y.

(* seal-stop: forge.ml makes Rs := Id Rs. *)
Module Rs : UT := Id Z.
Module Type U. Module Sub : SC := X. End U.
Module Na : U := Rs.
Definition s62 := Na.Sub.c.
