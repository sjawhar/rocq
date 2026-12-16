(* Rows F749 to F752 of misc/statement_report_functor.sh: what a copy's
   hidden body reaches. O : U hides Sub.FF, so each application of it is a
   copy of ST. Each statement names the field ST leaves without a body,
   beside what the hidden body reaches, where Print Assumptions names the
   reach alone (pinned): ka names R.K.c and qax (F749), kt names R.Kt.c
   and qax (F750) and kg names R.KG.L.d and gax (F751), below R; kw reads
   the copy through N, an alias of its owner, below the application R3 in
   the unsealed functor Wr's body, and names W.R3.KG.L.d and gax (F752). *)
Set Printing Fully Qualified.
Module Type E. End E.
Module Z : E. End Z.
Axiom qax : nat.
Axiom gax : nat.
Module Type KT. Parameter c : nat. End KT.
Module Type LT. Parameter d : nat. End LT.
Module Type KLT. Declare Module L : LT. End KLT.
Module Q. Definition c : nat := qax. End Q.
Module G (Y : E). Module L. Definition d : nat := gax. End L. End G.
Module Type ST.
  Declare Module K : KT.
  Declare Module Kt : KT.
  Declare Module KG : KLT.
End ST.
Module Type SUB. Declare Module FF (X : E) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U.
  Module Sub.
    Module FF (X : E) : ST.
      Module K := Q.
      Module Kt : KT := Q.
      Module KG := G Z.
    End FF.
  End Sub.
End O.
Module R := O.Sub.FF Z.
Definition ka : nat := R.K.c.
Definition kt : nat := R.Kt.c.
Definition kg : nat := R.KG.L.d.
Module N := O.Sub.
Module Wr (X : E). Module R3 := N.FF X. Definition v : nat := R3.KG.L.d. End Wr.
Module W := Wr Z.
Definition kw : nat := W.v.
Print Assumptions ka.
Print Assumptions kt.
Print Assumptions kg.
Print Assumptions kw.
