(* Row G34 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=ft, case rn-appl-dn.ax; slice_man.py
   --seed 1404): typed functor alias Gf : FUN := T, target appl, depth dn,
   route rn, variant ax; the kernel does not check it; Print Assumptions
   names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Type FUN (X : ELT). Parameter c : nat. End FUN.
Module Hq (Z : ELT). Module Gq (X : ELT) : MT. Definition c := ax. End Gq. End Hq.
Module Q := Hq B.
Module Type UD. Module M. Module Gf : FUN := Q.Gq. End M. End UD.
Declare Module D : UD.
Module S0 := D.M.Gf B.
Definition f : nat := S0.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
