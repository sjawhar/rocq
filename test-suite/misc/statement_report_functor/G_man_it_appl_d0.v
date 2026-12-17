(* Row G18 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=it, case ra-appl-d0.ax; slice_man.py
   --seed 1404): typed identity application Sub : MT := Id T, target appl,
   depth d0, route ra, variant ax; the kernel does not check it; Print
   Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Definition c := ax. End Hq.
Module Q := Hq B.
Module Type UD. Module Sub : MT := Id Q. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition f : nat := R.Sub.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
