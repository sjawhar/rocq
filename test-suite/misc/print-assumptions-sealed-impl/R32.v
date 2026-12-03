Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type T0. End T0.
Module Type TS. Parameter boom : False. End TS.
Module Type MT.
  Lemma f : (nat -> nat) -> nat -> nat. Proof. exact (fun _ n => n). Qed.
  Declare Module Outer (Y : T0) : TS.
End MT.
Module Type NT. Parameter q : nat. End NT.
Module N : NT.
  Module M : MT.
    #[bypass_check(guard)]
    Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
      match n with O => S (f g (g O)) | S _ => O end.
    Module Outer (Y : T0) : TS.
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
  End M.
  Module O1 := M.Outer M.
  Definition q : nat := match O1.boom return nat with end.
End N.
Print Assumptions N.q.
