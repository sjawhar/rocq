(* Rows G58 (fi) of misc/statement_report_functor.sh, a case of BET-1404's class space
   (gen_copy.py CROSS_CLASS=hb, case hb-sd-ta-man-d1f.ap; slice_class.py --seed 1404): O : UT := DF B, DF declared, UT's text giving FF its body, link K : MT := T, target man, depth d1f, variant ap.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type PT. Parameter p : nat. End PT.
Module Ga (X : ELT) : PT. Definition p := ax. End Ga.
Module Za := Ga B.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Y. Module G (W : ELT). Definition c := Za.p. End G. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Declare Module DF (Yq : ELT) : U.
Module Type SUBT. Module FF (X : ELT) : ST. Module K : MT := D2.K. End FF. End SUBT.
Module Type UT. Declare Module Sub : SUBT. End UT.
Module O : UT := DF B.
Module R := O.Sub.FF B.
Module S := R.K.G B.
Module Wr (X : ELT).
Module S := R.K.G B.
Definition k := S.c.
End Wr.
Module W := Wr B.
Module C : MT := R.K.
Module IdK (X : MT) : MT := X.
Module C2 := IdK R.K.
Module SL := C.G B.
Module SI := C2.G B.
Definition f : nat := S.c.
Definition fw : nat := W.k.
Definition fl : nat := SL.c.
Definition fi : nat := SI.c.
Print Assumptions f.
Print Assumptions fw.
Print Assumptions fl.
Print Assumptions fi.
