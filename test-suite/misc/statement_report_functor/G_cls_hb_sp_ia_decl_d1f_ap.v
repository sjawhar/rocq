(* Row G69 (f) of misc/statement_report_functor.sh. f reads S.c, S := R.K.G B, R := O.Sub.FF B, where
   O : U := Ou B is an ascribed application whose hidden body writes K := Id D2.K, D2.K : MT := Y, and
   Y's G gives c := Za.p, Za := Ga B sealed, p := ax. Print Assumptions names ax; the report must name ax
   and, beside it, S.c, the parameter the copy's text gives. fw, fl and fi are the same read in a functor
   body applied elsewhere and through C : MT := R.K and C2 := IdK R.K; fw is f's pair in the order
   check. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type PT. Parameter p : nat. End PT.
Module Ga (X : ELT) : PT. Definition p := ax. End Ga.
Module Za := Ga B.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Module G (W : ELT). Definition c := Za.p. End G. End Hq.
Module Y := Hq B.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module Ou (Yq : ELT). Module Sub. Module FF (X : ELT) : ST. Module K := Id D2.K. End FF. End Sub. End Ou.
Module O : U := Ou B.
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
