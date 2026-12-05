(* Row F180 (f180) of misc/statement_report_functor.sh, in the library T.AppSealW:
   F177's sealed module Ms, with its
   application I := Impl Z, inside the body of an unsealed functor W (Z : T0),
   read through R := W A. The report must name the flag unsafe-fixpoint on
   T.AppSealW.R.Ms.I.f.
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
Module W (Z : T0).
  Module Ms : TS.
    Module I := Impl Z.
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
End W.
Module R := W A.
Definition f180 : nat := match R.Ms.boom return nat with end.
Print Assumptions f180.
