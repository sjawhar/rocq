(* Rows G61 (f), V47 (fl) and V48 (fi) of misc/statement_report_functor.sh:
   the sealed O : U gives O.Sub.FF : ST the structure K as its body, where
   K.N declares the axiom c; R := O.Sub.FF B.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. C and C2 are sealed owners, so fl and fi name C's and
   C2's own N.c, as Print Assumptions does, and beside it R.K.N.c, what R.K reaches (V47, V48). *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U. Module Sub. Module FF (X : ELT) : ST. Module K. Module N. Axiom c : nat. End N. End K. End FF. End Sub. End O.
Module R := O.Sub.FF B.
Module Wr (X : ELT).
Definition k := R.K.N.c.
End Wr.
Module W := Wr B.
Module C : MT := R.K.
Module IdK (X : MT) : MT := X.
Module C2 := IdK R.K.
Definition f : nat := R.K.N.c.
Definition fw : nat := W.k.
Definition fl : nat := C.N.c.
Definition fi : nat := C2.N.c.
Print Assumptions f.
Print Assumptions fw.
Print Assumptions fl.
Print Assumptions fi.
