(* Row F178 (f178) of misc/statement_report_functor.sh, in the library T.AppBody:
   F149's proof of False with f in an application
   I := Impl Y inside the sealed functor's body Outer (Y : T0) : TS, read
   through O1 := Outer A. TS gives I an opaque f (IT); boom was typed in the
   body against I as Impl Y, whose f is a fixpoint whose guard check is
   bypassed. The report must name the flag unsafe-fixpoint on T.AppBody.O1.I.f.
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
Module Outer (Y : T0) : TS.
  Module I := Impl Y.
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
End Outer.
Module O1 := Outer A.
Definition f178 : nat := match O1.boom return nat with end.
Print Assumptions f178.
