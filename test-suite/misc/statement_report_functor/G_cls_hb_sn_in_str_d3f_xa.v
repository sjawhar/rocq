(* Row G60 (fw) of misc/statement_report_functor.sh: the structure O, with
   no seal, gives O.Sub.FF the structure K as its body, where K.N.G is a
   functor whose M declares the axiom c; R := O.Sub.FF B, S := R.K.N.G B.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type GT3. Declare Module M : CT. End GT3.
Module Type NT3. Declare Module G (W : ELT) : GT3. End NT3.
Module Type MT. Declare Module N : NT3. End MT.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O. Module Sub. Module FF (X : ELT). Module K. Module N. Module G (W : ELT). Module M. Axiom c : nat. End M. End G. End N. End K. End FF. End Sub. End O.
Module R := O.Sub.FF B.
Module S := R.K.N.G B.
Module Wr (X : ELT).
Module S := R.K.N.G B.
Definition k := S.M.c.
End Wr.
Module W := Wr B.
Module C : MT := R.K.
Module IdK (X : MT) : MT := X.
Module C2 := IdK R.K.
Module SL := C.N.G B.
Module SI := C2.N.G B.
Definition f : nat := S.M.c.
Definition fw : nat := W.k.
Definition fl : nat := SL.M.c.
Definition fi : nat := SI.M.c.
Print Assumptions f.
Print Assumptions fw.
Print Assumptions fl.
Print Assumptions fi.
