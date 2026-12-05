(* Row F183 (f183) of misc/statement_report_functor.sh, in the library T.AppSealR:
   F177's sealed module Ms read through
   R := F Ms, where F (X : TS) : FR has the body Sub := X (F150's form). boom
   was typed inside Ms against I as Impl A. The report must name the flag
   unsafe-fixpoint on T.AppSealR.Ms.I.f.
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
Module Type FR. Declare Module Sub : TS. End FR.
Module F (X : TS) : FR. Module Sub := X. End F.
Module R := F Ms.
Definition f183 : nat := match R.Sub.boom return nat with end.
Print Assumptions f183.
