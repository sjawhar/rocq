(* Row F224 (f224) of misc/statement_report_functor.sh, in the library
   T.PDeepFix: a reference that a functor's body makes through its
   parameter, read at an argument that the enclosing seal declares again
   without the body the term rests on. F's parameter type PT gives f the
   transparent body Impl0.f, a fixpoint whose guard check is bypassed, and
   F's body proves False by conversion through X.f (step's eq_refl). The
   argument is a plain structure A, Definition f := Impl0.f, in a plain
   submodule Sub of a plain sealed module Ms : TS, whose type gives Sub
   the type ST, ST giving A the type KT2, applied as R := F Sub.A; that
   seal gives A the type KT2, whose f is an opaque lemma. The report reads
   the argument's own declaration, its plain body, and names the flag
   unsafe-fixpoint on T.PDeepFix.Impl0.f. This tree's Print Assumptions is
   closed here, which names too little: pinned, not required. *)
Set Printing Fully Qualified.
Module Ax. Axiom axf : False. End Ax.
Module Type T0. End T0.
Module A0. End A0.
Module Type S0. Parameter boom : False. End S0.
Module Impl0.
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
End Impl0.
Module Type PT.
  Definition f : (nat -> nat) -> nat -> nat := Impl0.f.
End PT.
Module Type KT2.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
End KT2.
Module F (X : PT) : S0.
  Definition step (g : nat -> nat) : X.f g O = S (X.f g (g O)) :=
    eq_refl (X.f g O).
  Fixpoint no_fix (k : nat) : k = S k -> False :=
    match k with
    | O => fun H =>
        match H in _ = y return match y with O => True | S _ => False end with
        | eq_refl => I
        end
    | S k' => fun H =>
        no_fix k'
          (match H in _ = y return match y with O => True | S m => k' = m end with
           | eq_refl => eq_refl
           end)
    end.
  Definition boom : False :=
    no_fix (X.f (fun _ => O) O)
      (match (eq_refl : (fun _ : nat => O) O = O) in _ = y return X.f (fun _ => O) O = S (X.f (fun _ => O) y) with
       | eq_refl => step (fun _ => O)
       end).
End F.
Module Type ST. Declare Module A : KT2. End ST.
Module Type TS. Declare Module Sub : ST. Declare Module R : S0. End TS.
Module Ms : TS.
  Module Sub.
    Module A.
      Definition f : (nat -> nat) -> nat -> nat := Impl0.f.
    End A.
  End Sub.
  Module R := F Sub.A.
End Ms.
Definition f224 : nat := match Ms.R.boom return nat with end.
Print Assumptions f224.
