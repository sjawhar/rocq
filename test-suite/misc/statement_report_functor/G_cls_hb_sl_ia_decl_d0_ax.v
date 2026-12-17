(* Rows G59 (fw) of misc/statement_report_functor.sh, a case of BET-1404's class space
   (gen_copy.py CROSS_CLASS=hb, case hb-sl-ia-decl-d0.ax; slice_class.py --seed 1404): O : U := Ou, an ascribed alias, link K := Id T, target decl, depth d0, variant ax.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere, fl through a typed alias and fi through a sealed
   identity application of R.K at top level. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Definition c := ax. End Hq.
Module Y := Hq B.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type ST. Declare Module K : MT. End ST.
Module Type SUB. Declare Module FF (X : ELT) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module Ou. Module Sub. Module FF (X : ELT) : ST. Module K := Id D2.K. End FF. End Sub. End Ou.
Module O : U := Ou.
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
