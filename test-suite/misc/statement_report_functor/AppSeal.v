(* Row F177 (f177) of misc/statement_report_functor.sh, in the library T.AppSeal:
   an application inside a plain sealed module. Ms's
   type TS gives I := Impl A the type IT, whose f is an opaque lemma; inside
   Ms, boom was typed against I as Impl A, whose f is a fixpoint whose guard
   check is bypassed, and boom's proof rests on it by conversion (step's
   eq_refl). The report must name the flag unsafe-fixpoint on T.AppSeal.Ms.I.f:
   the term reads I.f as I is where it was typed, not as the environment holds
   it under TS; a checker that reads I.f under TS names nothing.
   This tree's Print Assumptions is closed here (vernac/assumptions.ml
   prefers the environment's opaque body), which names too little: pinned,
   not required. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A. End A.
Module Type S0. Parameter boom : False. End S0.
Module Impl (Y : T0).
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
End Impl.
Module Type IT.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
End IT.
Module Type TS. Declare Module I : IT. Parameter boom : False. End TS.
Module Ms : TS.
  Module I := Impl A.
  Definition step (g : nat -> nat) : I.f g O = S (I.f g (g O)) :=
    eq_refl (I.f g O).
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
  Definition boom_aux (g : nat -> nat) (H : g O = O) : False :=
    no_fix (I.f g O)
      (match H in _ = y return I.f g O = S (I.f g y) with
       | eq_refl => step g
       end).
  Definition boom : False := boom_aux (fun _ => O) eq_refl.
End Ms.
Definition f177 : nat := match Ms.boom return nat with end.
Print Assumptions f177.
