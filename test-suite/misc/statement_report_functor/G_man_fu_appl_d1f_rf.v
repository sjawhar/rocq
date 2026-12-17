(* Row G27 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=fu, case rf-appl-d1f.ax;
   slice_man.py --seed 1404): untyped functor alias Gf := T, target appl,
   depth d1f, route rf, variant ax; the kernel does not check it; Print
   Assumptions names ax, which the report must name too. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Hq (Z : ELT). Module Gq (X : ELT) : MT. Module G (W : ELT). Definition c := ax. End G. End Gq. End Hq.
Module Q := Hq B.
Module Type UD. Module Gf := Q.Gq. End UD.
Module Type FT. Declare Module D : UD. End FT.
Module F (X : ELT) : FT. Declare Module D : UD. End F.
Module R := F A.
Module S0 := R.D.Gf B.
Module S := S0.G B.
Definition f : nat := S.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
