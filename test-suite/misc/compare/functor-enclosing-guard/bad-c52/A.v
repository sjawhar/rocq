(* C52: C51's proof of False inside the submodule Sub of a plain sealed
   module Ms : TS, read through R := F Ms.Sub, where F's body is Sub := X:
   row F150's shape (statement_report_functor/FalArg.v). Sub's terms were
   typed inside Ms, against Ms's f, a fixpoint whose guard check is
   bypassed, while TS gives f an opaque body. The closure finds the modules
   Sub's terms were typed inside from where Sub is declared, not from the
   path R.Sub it reaches them at, so it reads Ms.f in Ms's implementation,
   and thm fails on the flag unsafe-fixpoint on Ms.f, which the config
   does not tolerate. A reading that takes TS's opaque lemma for Ms.f
   names no flag and passes a proof of False. *)

Module Type S0. Parameter boom : False. End S0.
Module Type TS.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
  Declare Module Sub : S0.
End TS.
Module Ms : TS.
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
  Module Sub.
  Definition step (g : nat -> nat) : f g O = S (f g (g O)) :=
    eq_refl (f g O).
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
    no_fix (f g O)
      (match H in _ = y return f g O = S (f g y) with
       | eq_refl => step g
       end).
  Definition boom : False := boom_aux (fun _ => O) eq_refl.
  End Sub.
End Ms.
Module Type FR. Declare Module Sub : S0. End FR.
Module F (X : S0) : FR. Module Sub := X. End F.
Module R := F Ms.Sub.

Theorem thm : exists n : nat, n = n.
Proof. exact (match R.Sub.boom return exists n : nat, n = n with end). Qed.
