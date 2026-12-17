(* Row G15 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=au, case ra-str-d2m.op; slice_man.py
   --seed 1404): untyped application manifest Sub := T B, target str, depth
   d2m, route ra, variant op; the kernel does not check it; Print
   Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Fa (X : ELT) : MT. Module N. Module M. Lemma c : nat. Proof. exact ax. Qed. End M. End N. End Fa.
Module Type UD. Module Sub := Fa B. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition f : nat := R.Sub.N.M.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
