(* Rows V52 (fl), V53 (fi) of misc/statement_report_functor.sh, a case of BET-1404's class space
   (gen_copy.py CROSS_CLASS=hb, case hb-sd-ua-decl-d0.xa): O : UT := DF B, DF declared, UT's text giving FF its body, link K := T, target decl, depth d0, variant xa.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. C and C2 are sealed owners, so fl and fi name C's and
   C2's own c, as Print Assumptions does, and beside it R.K.c, what R.K reaches. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type MT. Parameter c : nat. End MT.
Module Hq (X : ELT). Axiom c : nat. End Hq.
Module Y := Hq B.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Declare Module DF (Yq : ELT) : U.
Module Type SUBT. Module FF (X : ELT) : ST. Module K := D2.K. End FF. End SUBT.
Module Type UT. Declare Module Sub : SUBT. End UT.
Module O : UT := DF B.
Module R := O.Sub.FF B.
Module Wr (X : ELT).
Definition k := R.K.c.
End Wr.
Module W := Wr B.
Module C : MT := R.K.
Module IdK (X : MT) : MT := X.
Module C2 := IdK R.K.
Definition f : nat := R.K.c.
Definition fw : nat := W.k.
Definition fl : nat := C.c.
Definition fi : nat := C2.c.
Print Assumptions f.
Print Assumptions fw.
Print Assumptions fl.
Print Assumptions fi.
