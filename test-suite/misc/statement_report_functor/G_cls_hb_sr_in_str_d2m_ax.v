(* Rows G64 (fl) of misc/statement_report_functor.sh, a case of BET-1404's class space
   (gen_copy.py CROSS_CLASS=hb, case hb-sr-in-str-d2m.ax; slice_class.py --seed 1404): FF : STB, STB's text giving K a closed body, link the structure K, target str, depth d2m, variant ax.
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
