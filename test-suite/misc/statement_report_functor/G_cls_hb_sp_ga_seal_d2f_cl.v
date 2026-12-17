(* Row G62 (fw) of misc/statement_report_functor.sh: O : U := Ou B, a
   sealed application, whose Sub.FF : ST has the body K := Y.Sb.Gs B, the
   application of the functor Gs of the sealed Y.Sb : SBT, whose N.G
   defines c := 0; R := O.Sub.FF B, S := R.K.N.G B.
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
