(* Row G71 (f) of misc/statement_report_functor.sh. f reads O.D.Sub.N.c, where O : OT declares D : UD,
   and UD holds a sealed structure Sub : MT with a body: N := Gn B, Gn's c := ax. Print Assumptions names
   ax; the report must name ax and, beside it, O.D.Sub.N.c (rule 4). fw is the same read in a functor
   body applied elsewhere, f's pair in the order check. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Type UD. Module Sub : MT. Module Gn (W : ELT). Definition c := ax. End Gn. Module N := Gn B. End Sub. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module O : OT. Declare Module D : UD. End O.
Module Wr (X : ELT).
Definition k := O.D.Sub.N.c.
End Wr.
Module W := Wr B.
Definition f : nat := O.D.Sub.N.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
