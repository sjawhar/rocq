(* Row G57 (f) of misc/statement_report_functor.sh: the type UD gives the
   sealed Sub : MT a body whose N.M.L declares the axiom c, and the
   declared D : UD is read with no application on the path.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type LT3. Declare Module L : CT. End LT3.
Module Type NT3. Declare Module M : LT3. End NT3.
Module Type MT. Declare Module N : NT3. End MT.
Module Type UD. Module Sub : MT. Module N. Module M. Module L. Axiom c : nat. End L. End M. End N. End Sub. End UD.
Declare Module D : UD.
Module Wr (X : ELT).
Definition k := D.Sub.N.M.L.c.
End Wr.
Module W := Wr B.
Definition f : nat := D.Sub.N.M.L.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
