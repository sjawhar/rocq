(* Rows F755 and F756 of misc/statement_report_functor.sh: the declared
   D's own type writes Sub : MT := Id D2.K, an identity application whose
   argument is a module of another declared module's type, and Y.c reaches
   ax2 through Z := G B. In Typed, D2's type writes K : MT := Y, a typed
   manifest the kernel does not check, so both parameters are named beside
   what Y.c reaches: D.Sub.c, D2.K.c and ax2 (F755, pinned). In Untyped,
   D2's type writes K := Y, an alias the kernel checks, so only Sub's
   parameter is named beside it: D.Sub.c and ax2 (F756, pinned). Print
   Assumptions names ax2 in both. *)
Set Printing Fully Qualified.

Module Typed.
Module Type T. End T.
Module B. End B.
Axiom ax2 : nat.
Module Type PT. Parameter p : nat. End PT.
Module G (X : T) : PT. Definition p := ax2. End G.
Module Z := G B.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Y. Definition c := Z.p. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Declare Module D : UD.
Definition s : nat := D.Sub.c.
End Typed.

Module Untyped.
Module Type T. End T.
Module B. End B.
Axiom ax2 : nat.
Module Type PT. Parameter p : nat. End PT.
Module G (X : T) : PT. Definition p := ax2. End G.
Module Z := G B.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Y. Definition c := Z.p. End Y.
Module Type UD2. Module K := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Declare Module D : UD.
Definition s : nat := D.Sub.c.
End Untyped.

Print Assumptions Typed.s.
Print Assumptions Untyped.s.
