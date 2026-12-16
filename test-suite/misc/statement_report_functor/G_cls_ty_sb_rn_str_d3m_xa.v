(* Rows G57 (f) of misc/statement_report_functor.sh, a case of BET-1404's class space
   (gen_copy.py CROSS_CLASS=ty, case ty-sb-rn-str-d3m.xa; slice_class.py --seed 1404): a sealed structure Sub : MT with a body in UD, target str, depth d3m, route rn, variant xa.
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
