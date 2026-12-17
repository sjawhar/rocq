(* Row G56 (fw) of misc/statement_report_functor.sh: the type UD writes the
   untyped alias Sub := D2.K, and the declared D2's type writes the typed
   manifest K : MT := Y, which the kernel does not check. MT writes the
   manifest N : CT := Z0, with c := 0, while Y.N := Gn B has c := ax.
   R := F A, where the body of the functor F, sealed by FT, declares D : UD.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Z0. Definition c := 0. End Z0.
Module Type MT. Module N : CT := Z0. End MT.
Module Y. Module Gn (W : ELT). Definition c := ax. End Gn. Module N := Gn B. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub := D2.K. End UD.
Module Type FT. Declare Module D : UD. End FT.
Module F (X : ELT) : FT. Declare Module D : UD. End F.
Module R := F A.
Module Wr (X : ELT).
Definition k := R.D.Sub.N.c.
End Wr.
Module W := Wr B.
Definition f : nat := R.D.Sub.N.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
