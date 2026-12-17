(* Rows G63 (fl) and V51 (fl) of misc/statement_report_functor.sh:
   O : U := Ou B, a sealed application, whose Sub.FF : ST has the body
   K := Q, an untyped alias of the application Q := Hq B, whose N.M
   declares the axiom c; R := O.Sub.FF B.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. C is a sealed owner, so fl names C's own N.M.c, as
   Print Assumptions does, and beside it R.K.N.M.c, what R.K reaches (V51). *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Hq (X : ELT). Module N. Module M. Axiom c : nat. End M. End N. End Hq.
Module Q := Hq B.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module Ou (Yq : ELT). Module Sub. Module FF (X : ELT) : ST. Module K := Q. End FF. End Sub. End Ou.
Module O : U := Ou B.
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
