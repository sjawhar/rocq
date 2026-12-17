(* Row G72 (f) of misc/statement_report_functor.sh. f reads S.M.c, S := R.Sub.N.G B, R := IdU D, where
   the declared module D's type writes Sub : MT := Id Y, a typed identity application the kernel does
   not check, and Y's N.G.M gives c := Za.p, Za := Ga B sealed, p := ax. Print Assumptions names ax; the
   report must name ax and, beside it, S.M.c (rule 4). fw is the same read in a functor body applied
   elsewhere, f's pair in the order check. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type PT. Parameter p : nat. End PT.
Module Ga (X : ELT) : PT. Definition p := ax. End Ga.
Module Za := Ga B.
Module Type CT. Parameter c : nat. End CT.
Module Type GT3. Declare Module M : CT. End GT3.
Module Type NT3. Declare Module G (W : ELT) : GT3. End NT3.
Module Type MT. Declare Module N : NT3. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Module G (W : ELT). Module M. Definition c := Za.p. End M. End G. End N. End Y.
Module Type UD. Module Sub : MT := Id Y. End UD.
Declare Module D : UD.
Module IdU (X : UD) := X.
Module R := IdU D.
Module S := R.Sub.N.G B.
Module Wr (X : ELT).
Module S := R.Sub.N.G B.
Definition k := S.M.c.
End Wr.
Module W := Wr B.
Definition f : nat := S.M.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
