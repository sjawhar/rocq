(* Row G16 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=ft, case ra-seal-d1m.op;
   slice_man.py --seed 1404): typed functor alias Gf : FUN := T, target
   seal, depth d1m, route ra, variant op; the kernel does not check it;
   Print Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Type FUN (X : ELT). Declare Module N : CT. End FUN.
Module Type SBT. Declare Module Gs (X : ELT) : MT. End SBT.
Module Y. Module Sb : SBT. Module Gs (X : ELT). Module N. Lemma c : nat. Proof. exact ax. Qed. End N. End Gs. End Sb. End Y.
Module Type UD. Module Gf : FUN := Y.Sb.Gs. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S0 := R.Gf B.
Definition f : nat := S0.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
