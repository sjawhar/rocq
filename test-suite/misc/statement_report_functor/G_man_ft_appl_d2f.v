(* Row G10 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=ft, case ra-appl-d2f.op;
   slice_man.py --seed 1404): typed functor alias Gf : FUN := T, target
   appl, depth d2f, route ra, variant op; the kernel does not check it;
   Print Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module G (W : ELT) : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Type FUN (X : ELT). Declare Module N : NT. End FUN.
Module Hq (Z : ELT). Module Gq (X : ELT) : MT. Module N. Module G (W : ELT). Lemma c : nat. Proof. exact ax. Qed. End G. End N. End Gq. End Hq.
Module Q := Hq B.
Module Type UD. Module Gf : FUN := Q.Gq. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S0 := R.Gf B.
Module S := S0.N.G B.
Definition f : nat := S.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
