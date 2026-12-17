(* Row G73 (f) of misc/statement_report_functor.sh. f reads S.M.c, S := R.K.N.G B, R := O.Sub.FF B,
   where the sealed O : U's hidden body writes K := Id D2.K, D2.K : MT := Y, and Y's N.G.M gives c := 0.
   Print Assumptions names nothing; the report must name S.M.c, the parameter the copy's text gives. fw,
   fl and fi are the same read in a functor body applied elsewhere and through C : MT := R.K and
   C2 := IdK R.K; fw is f's pair in the order check. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type GT3. Declare Module M : CT. End GT3.
Module Type NT3. Declare Module G (W : ELT) : GT3. End NT3.
Module Type MT. Declare Module N : NT3. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Module G (W : ELT). Module M. Definition c := 0. End M. End G. End N. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U. Module Sub. Module FF (X : ELT) : ST. Module K := Id D2.K. End FF. End Sub. End O.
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
