(* Row F184 (f184) of misc/statement_report_functor.sh, in the library T.SealFixBody:
   F179 with the bypassed fixpoint written in
   KT and in K themselves. The report must name the flag unsafe-fixpoint on
   T.SealFixBody.O1.K.f.
   This tree's Print Assumptions is closed here (vernac/assumptions.ml
   prefers the environment's opaque body), which names too little: pinned,
   not required. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A. End A.
Module Type S0. Parameter boom : False. End S0.
Module Type KT.
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
End KT.
Module Type KT2.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
End KT2.
Module Type TS. Declare Module K : KT2. Parameter boom : False. End TS.
Module Outer (Y : T0) : TS.
  Module K : KT.
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
  End K.
  Definition step (g : nat -> nat) : K.f g O = S (K.f g (g O)) :=
    eq_refl (K.f g O).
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
    no_fix (K.f g O)
      (match H in _ = y return K.f g O = S (K.f g y) with
       | eq_refl => step g
       end).
  Definition boom : False := boom_aux (fun _ => O) eq_refl.
End Outer.
Module O1 := Outer A.
Definition f184 : nat := match O1.boom return nat with end.
Print Assumptions f184.
