(* Rows G62 (fw) of misc/statement_report_functor.sh, a case of BET-1404's class space
   (gen_copy.py CROSS_CLASS=hb, case hb-sp-ga-seal-d2f.cl; slice_class.py --seed 1404): O : U := Ou B, an ascribed application, link K := T B, T an unsealed functor, target seal, depth d2f, variant cl.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module G (W : ELT) : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Type SBT. Declare Module Gs (X : ELT) : MT. End SBT.
Module Y. Module Sb : SBT. Module Gs (X : ELT). Module N. Module G (W : ELT). Definition c := 0. End G. End N. End Gs. End Sb. End Y.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module Ou (Yq : ELT). Module Sub. Module FF (X : ELT) : ST. Module K := Y.Sb.Gs B. End FF. End Sub. End Ou.
Module O : U := Ou B.
Module R := O.Sub.FF B.
Module S := R.K.N.G B.
Module Wr (X : ELT).
Module S := R.K.N.G B.
Definition k := S.c.
End Wr.
Module W := Wr B.
Module C : MT := R.K.
Module IdK (X : MT) : MT := X.
Module C2 := IdK R.K.
Module SL := C.N.G B.
Module SI := C2.N.G B.
Definition f : nat := S.c.
Definition fw : nat := W.k.
Definition fl : nat := SL.c.
Definition fi : nat := SI.c.
Print Assumptions f.
Print Assumptions fw.
Print Assumptions fl.
Print Assumptions fi.
