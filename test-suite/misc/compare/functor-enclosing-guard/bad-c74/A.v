(* C74: an answer that proves thm through row F227's shape
   (statement_report_functor/PDeclAx.v), with nothing permitted: a declared
   module A : PT, Declare Module A : PT, in the plain sealed module Ms : TS,
   whose type gives A the type KT2, an opaque lemma, applied through the
   functor F's parameter as R := F A. F's body proves False by matching on
   proj2_sig X.c, which rests on the axiom Ax.axf that PT gives A.c. The
   closure reads the argument's own declaration, its type PT, for Ms.A.c, and
   thm fails on the axiom Top.A.Ax.axf, which the config does not permit. A
   reading that takes TS's KT2 for Ms.A.c reads the opaque lemma, names no
   axiom and passes. *)

Module Ax. Axiom axf : False. End Ax.
Module Type T0. End T0.
Module A0. End A0.
Module Type S0. Parameter boom : False. End S0.
Module Impl0.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 1 (or_intror Ax.axf).
End Impl0.
Module Type PT.
  Definition c : {n : nat | n = 0 \/ False} := Impl0.c.
End PT.
Module Type KT2.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
End KT2.
Module F (X : PT) : S0.
  Definition boom : False := match proj2_sig X.c with
    | or_introl h => match h in _ = k return (match k with 0 => False | S _ => True end) with eq_refl => I end
    | or_intror e => e end.
End F.
Module Type TS. Declare Module A : KT2. Declare Module R : S0. End TS.
Module Ms : TS.
  Declare Module A : PT.
  Module R := F A.
End Ms.

Theorem thm : exists n : nat, n = n.
Proof. exists (match Ms.R.boom return nat with end). reflexivity. Qed.
