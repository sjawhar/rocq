(* Row G14 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=it, case ra-seal-d2f.op;
   slice_man.py --seed 1404): typed identity application Sub : MT := Id T,
   target seal, depth d2f, route ra, variant op; the kernel does not check
   it; Print Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module G (W : ELT) : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Y. Module Sb : MT. Module N. Module G (W : ELT). Lemma c : nat. Proof. exact ax. Qed. End G. End N. End Sb. End Y.
Module Type UD. Module Sub : MT := Id Y.Sb. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S := R.Sub.N.G B.
Definition f : nat := S.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
