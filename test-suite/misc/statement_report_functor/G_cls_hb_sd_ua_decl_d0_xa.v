(* Rows V52 (fl) and V53 (fi) of misc/statement_report_functor.sh:
   O : UT := DF B, where DF is a functor declared with no body, and UT's
   text gives O.Sub.FF the body K := D2.K, an untyped alias of the manifest
   K : MT := Y that the declared D2's type writes and the kernel does not
   check; Y := Hq B declares the axiom c, and R := O.Sub.FF B.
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
