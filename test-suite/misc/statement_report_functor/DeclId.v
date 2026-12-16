(* Rows F753 and F754 of misc/statement_report_functor.sh: a typed manifest
   K : KT := Y of the declared D's own type, which the kernel does not
   check. s reads it through the identity application R2 := Id D, so the
   base's reading tries an application, r-same does not bind, and the
   report names the parameter D.K.c beside yax, which Y.c reaches, where
   Print Assumptions names yax alone (F753, pinned). sd reads D.K.c
   directly: the base's reading tries no application, so the report is the
   base's, yax, as Print Assumptions names it (F754). *)
Set Printing Fully Qualified.
Module Type KT. Parameter c : nat. End KT.
Axiom yax : nat.
Module Y. Definition c : nat := yax. End Y.
Module Type DT. Module K : KT := Y. End DT.
Declare Module D : DT.
Module Id (X : DT) := X.
Module R2 := Id D.
Definition s : nat := R2.K.c.
Definition sd : nat := D.K.c.
Print Assumptions s.
Print Assumptions sd.
