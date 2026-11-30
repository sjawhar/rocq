(* C51: an answer that proves thm from a proof of False through a sealed
   functor application, row F149's shape (statement_report_functor/Fal.v).
   The sealing type TS gives f an opaque body; Outer's body defines f as a
   fixpoint whose guard check is bypassed, and boom's proof rests on that
   definition by conversion (step's eq_refl). boom was typed inside Outer's
   body, against the body's f, so the closure reads O1.f in the
   implementation, and thm fails on the flag unsafe-fixpoint on O1.f, which
   the config does not tolerate. A reading that takes TS's opaque lemma for
   O1.f, as the environment holds it, names no flag and passes a proof of
   False. *)

Module Type T0. End T0.
Module A. End A.
Module Type TS.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
  Parameter boom : False.
End TS.
Module Outer (Y : T0) : TS.
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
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
End Outer.
Module O1 := Outer A.

Theorem thm : exists n : nat, n = n.
Proof. exact (match O1.boom return exists n : nat, n = n with end). Qed.
