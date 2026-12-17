(* Row G26 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=it, case ra-iappl-d1m.ax;
   slice_man.py --seed 1404): typed identity application Sub : MT := Id T,
   target iappl, depth d1m, route ra, variant ax; the kernel does not check
   it; Print Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Module N. Definition c := ax. End N. End Hq.
Module Q0 := Hq B.
Module IdQ (X : MT) := X.
Module Q := IdQ Q0.
Module Type UD. Module Sub : MT := Id Q. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition f : nat := R.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
