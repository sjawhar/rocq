(* Row G64 (fl) of misc/statement_report_functor.sh: the structure O gives
   O.Sub.FF : STB the structure K as its body, whose N.M.c := ax, while
   STB's text gives K a body whose N.M.c := 0; R := O.Sub.FF B.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module Type STB. Module K : MT. Module N. Module M. Definition c := 0. End M. End N. End K. End STB.
Module O. Module Sub. Module FF (X : ELT) : STB. Module K. Module N. Module M. Definition c := ax. End M. End N. End K. End FF. End Sub. End O.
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
