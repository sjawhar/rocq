(* Rows V58 (fl) and V59 (fi) of misc/statement_report_functor.sh: the
   structure O, with no seal, gives O.Sub.FF the body K := Id Y.Sb, an
   identity application of the sealed Y.Sb : MT, whose N.M declares the
   axiom c; R := O.Sub.FF B.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. C and C2 are sealed owners, so fl and fi name C's and
   C2's own N.M.c, as Print Assumptions does, and beside it Y.Sb.N.M.c, what R.K reaches. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Y. Module Sb : MT. Module N. Module M. Axiom c : nat. End M. End N. End Sb. End Y.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O. Module Sub. Module FF (X : ELT). Module K := Id Y.Sb. End FF. End Sub. End O.
Module R := O.Sub.FF B.
Module Wr (X : ELT).
Definition k := R.K.N.M.c.
End Wr.
Module W := Wr B.
Module C : MT := R.K.
Module IdK (X : MT) : MT := X.
Module C2 := IdK R.K.
Definition f : nat := R.K.N.M.c.
Definition fw : nat := W.k.
Definition fl : nat := C.N.M.c.
Definition fi : nat := C2.N.M.c.
Print Assumptions f.
Print Assumptions fw.
Print Assumptions fl.
Print Assumptions fi.
