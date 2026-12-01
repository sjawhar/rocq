(* C64: an answer that proves thm through row F217's shape
   (statement_report_functor/POutAx.v), with nothing permitted: a plain
   structure A, Definition c := Impl0.c, in the body of the sealed functor
   Outer (Y : T0) : TS, read through O1 := Outer A0; TS gives A the type
   KT2, an opaque lemma, and Outer's body applies F to A. F's body proves
   False by matching on proj2_sig X.c, which rests on the axiom Ax.axf. The
   closure reads the argument's own body for O1.R's reference to A.c, and
   thm fails on the axiom Top.A.Ax.axf, which the config does not permit. A
   reading that takes TS's KT2 reads the opaque lemma, names no axiom and
   passes. *)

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
Module Outer (Y : T0) : TS.
  Module A.
    Definition c : {n : nat | n = 0 \/ False} := Impl0.c.
  End A.
  Module R := F A.
End Outer.
Module O1 := Outer A0.

Theorem thm : exists n : nat, n = n.
Proof. exists (match O1.R.boom return nat with end). reflexivity. Qed.
