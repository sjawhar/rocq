(* Row F220 (f220) of misc/statement_report_functor.sh, in the library
   T.PReadFix: a reference that a functor's body makes through its
   parameter, read at an argument that the enclosing seal declares again
   without the body the term rests on. F's parameter type PT gives f the
   transparent body Impl0.f, a fixpoint whose guard check is bypassed, and
   F's body proves False by conversion through X.f (step's eq_refl). The
   argument is a plain structure A, Definition f := Impl0.f, in a plain
   sealed module Ms : TS, read through R2 := G Ms, G's body Sub := X; that
   seal gives A the type KT2, whose f is an opaque lemma. The report reads
   the argument's own declaration, its plain body, and names the flag
   unsafe-fixpoint on T.PReadFix.Impl0.f. This tree's Print Assumptions is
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
Module Type TS. Declare Module A : KT2. Declare Module R : S0. End TS.
Module Ms : TS.
  Module A.
    Definition f : (nat -> nat) -> nat -> nat := Impl0.f.
  End A.
  Module R := F A.
End Ms.
Module Type FR. Declare Module Sub : TS. End FR.
Module G (X : TS) : FR. Module Sub := X. End G.
Module R2 := G Ms.
Definition f220 : nat := match R2.Sub.R.boom return nat with end.
Print Assumptions f220.
