(* Row G29 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=at, case ri-str-d2f.ax; slice_man.py
   --seed 1404): typed application manifest Sub : MT := T B, target str,
   depth d2f, route ri, variant ax; the kernel does not check it; Print
   Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module G (W : ELT) : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Fa (X : ELT) : MT. Module N. Module G (W : ELT). Definition c := ax. End G. End N. End Fa.
Module Type UD. Module Sub : MT := Fa B. End UD.
Declare Module D : UD.
Module IdU (X : UD) := X.
Module R := IdU D.
Module S := R.Sub.N.G B.
Definition f : nat := S.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
