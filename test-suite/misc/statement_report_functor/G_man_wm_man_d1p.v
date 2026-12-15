(* Row G30 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=wm, case ra-man-d1p.ax; slice_man.py
   --seed 1404): with constraint UD0 with Module Sub := T, target man, depth
   d1p, route ra, variant ax; the kernel checks this manifest, not the one
   D2's type writes below it; Print Assumptions names ax, which the report
   must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Y. Module Gn (W : ELT). Definition c := ax. End Gn. Module N := Gn B. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD0. Declare Module Sub : MT. End UD0.
Module Type UD := UD0 with Module Sub := D2.K.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition f : nat := R.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
