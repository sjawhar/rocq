(* Row G70 (f) of misc/statement_report_functor.sh. f reads S.c, S := R.Sub.G B, R := IdU D, where the
   declared module D's type writes Sub : MT := Y, a manifest the kernel does not check, and Y's G gives
   c := ax. Print Assumptions names ax; the report must name ax and, beside it, S.c (rule 4). fw is the
   same read in a functor body applied elsewhere, f's pair in the order check. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Y. Module G (W : ELT). Definition c := ax. End G. End Y.
Module Type UD. Module Sub : MT := Y. End UD.
Declare Module D : UD.
Module IdU (X : UD) := X.
Module R := IdU D.
Module S := R.Sub.G B.
Module Wr (X : ELT).
Module S := R.Sub.G B.
Definition k := S.c.
End Wr.
Module W := Wr B.
Definition f : nat := S.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
