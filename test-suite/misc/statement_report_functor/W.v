(* Rows F34 (gw) and F35 (gwi) of misc/statement_report_functor.sh, in the
   library T.W: the source of dispatch://BET-1404/artifact/bet1404-pa-with-txt.
   DM.R is the application M21 reached through a declared module's
   'with Module R := M21', in the public view (gw) and from an
   implementation body (gwi). *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module M21 := FTh Z.
Module Type HT. Declare Module R : ST. End HT.
Declare Module DM : HT with Module R := M21.
Definition gw := DM.R.q.
Print Assumptions gw.
(* the same, read from an implementation body *)
Module SW : ST. Definition q := DM.R.q. End SW.
Definition gwi := SW.q.
Print Assumptions gwi.
