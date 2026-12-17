(* Row G58 (fi) of misc/statement_report_functor.sh: O : UT := DF B,
   where DF is a functor declared with no body, and UT's text gives
   O.Sub.FF the body K : MT := D2.K, a typed alias of the manifest
   K : MT := Y that the declared D2's type writes and the kernel does not
   check; R := O.Sub.FF B. Y.G's c is Za.p, where Za := Ga B is a sealed
   application whose p := ax.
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
