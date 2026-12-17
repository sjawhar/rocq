(* Row G25 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=fu, case ra-aappl-d2m.ax;
   slice_man.py --seed 1404): untyped functor alias Gf := T, target aappl,
   depth d2m, route ra, variant ax; the kernel does not check it; Print
   Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Hq (Z : ELT). Module Gq (X : ELT) : MT. Module N. Module M. Definition c := ax. End M. End N. End Gq. End Hq.
Module Q0 := Hq B.
Module Q := Q0.
Module Type UD. Module Gf := Q.Gq. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S0 := R.Gf B.
Definition f : nat := S0.N.M.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
