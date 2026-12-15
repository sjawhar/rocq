(* Row G19 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=it, case rn-appl-d2m.ax;
   slice_man.py --seed 1404): typed identity application Sub : MT := Id T,
   target appl, depth d2m, route rn, variant ax; the kernel does not check
   it; Print Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Module N. Module M. Definition c := ax. End M. End N. End Hq.
Module Q := Hq B.
Module Type UD. Module Sub : MT := Id Q. End UD.
Declare Module D : UD.
Definition f : nat := D.Sub.N.M.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
