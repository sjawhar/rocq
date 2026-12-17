(* Row G21 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=iu, case ra-man-d1f.op; slice_man.py
   --seed 1404): untyped identity application Sub := Id T, target man, depth
   d1f, route ra, variant op; the kernel checks this manifest, not the one
   D2's type writes below it; Print Assumptions names ax, which the report
   must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Id (X : MT) := X.
Module Y. Module G (W : ELT). Lemma c : nat. Proof. exact ax. Qed. End G. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub := Id D2.K. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S := R.Sub.G B.
Definition f : nat := S.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
