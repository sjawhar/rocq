(* Row G28 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=iu, case ro-str-d2f.ax; slice_man.py
   --seed 1404): untyped identity application Sub := Id T, target str, depth
   d2f, route ro, variant ax; the kernel checks this manifest; Print
   Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module G (W : ELT) : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Module G (W : ELT). Definition c := ax. End G. End N. End Y.
Module Type UD. Module Sub := Id Y. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module O : OT. Declare Module D : UD. End O.
Module S := O.D.Sub.N.G B.
Definition f : nat := S.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
