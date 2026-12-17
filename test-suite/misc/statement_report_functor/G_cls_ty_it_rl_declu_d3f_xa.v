(* Row G55 (fw) of misc/statement_report_functor.sh: the type UD writes the
   typed identity application Sub : MT := Id D2.K, and the declared D2's
   type writes the untyped alias K := Y. O : OT := Ou, a sealed alias of a
   structure that declares D : UD; S := O.D.Sub.N.G B, where Y.N.G is a
   functor whose M declares the axiom c.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module Type CT. Parameter c : nat. End CT.
Module Type GT3. Declare Module M : CT. End GT3.
Module Type NT3. Declare Module G (W : ELT) : GT3. End NT3.
Module Type MT. Declare Module N : NT3. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Module G (W : ELT). Module M. Axiom c : nat. End M. End G. End N. End Y.
Module Type UD2. Module K := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module Ou. Declare Module D : UD. End Ou.
Module O : OT := Ou.
Module S := O.D.Sub.N.G B.
Module Wr (X : ELT).
Module S := O.D.Sub.N.G B.
Definition k := S.M.c.
End Wr.
Module W := Wr B.
Definition f : nat := S.M.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
