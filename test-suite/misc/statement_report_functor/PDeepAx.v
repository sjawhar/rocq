(* Row F225 (f225) of misc/statement_report_functor.sh, in the library
   T.PDeepAx: a reference that a functor's body makes through its
   parameter, read at an argument that the enclosing seal declares again
   without the body the term rests on. F's parameter type PT gives c the
   transparent body Impl0.c := exist _ 1 (or_intror Ax.axf), and F's body
   proves False by matching on proj2_sig X.c, which needs proj1_sig X.c to
   reduce to 1. The argument is a plain structure A, Definition c :=
   Impl0.c, in a plain submodule Sub of a plain sealed module Ms : TS,
   whose type gives Sub the type ST, ST giving A the type KT2, applied as
   R := F Sub.A; that seal gives A the type KT2, whose c is an opaque
   lemma. The report reads the argument's own declaration, its plain body,
   and names the axiom T.PDeepAx.Ax.axf. This tree's Print Assumptions is
   closed here, which names too little: pinned, not required. *)
Set Printing Fully Qualified.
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
Module Type ST. Declare Module A : KT2. End ST.
Module Type TS. Declare Module Sub : ST. Declare Module R : S0. End TS.
Module Ms : TS.
  Module Sub.
    Module A.
      Definition c : {n : nat | n = 0 \/ False} := Impl0.c.
    End A.
  End Sub.
  Module R := F Sub.A.
End Ms.
Definition f225 : nat := match Ms.R.boom return nat with end.
Print Assumptions f225.
