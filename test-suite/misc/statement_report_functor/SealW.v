(* Row F185 (f185) of misc/statement_report_functor.sh, in the library T.SealW:
   a module K : KT sealed inside a plain sealed
   module Ms : TS, Ms inside the body of an unsealed functor W (Z : T0), read
   through R := W A. KT gives f the transparent body Impl0.f, a fixpoint whose
   guard check is bypassed; TS gives K the type KT2, whose f is an opaque
   lemma. boom was typed inside Ms against KT. The report must name the flag
   unsafe-fixpoint on T.SealW.Impl0.f, as the base does.
   This tree's Print Assumptions is closed here (vernac/assumptions.ml
   prefers the environment's opaque body), which names too little: pinned,
   not required. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A. End A.
Module Type S0. Parameter boom : False. End S0.
Module Impl0.
  #[bypass_check(guard)]
  Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
    match n with
    | O => S (f g (g O))
    | S _ => O
    end.
End Impl0.
Module Type KT. Definition f : (nat -> nat) -> nat -> nat := Impl0.f. End KT.
Module Type KT2.
  Lemma f : (nat -> nat) -> nat -> nat.
  Proof. exact (fun _ n => n). Qed.
End KT2.
Module Type TS. Declare Module K : KT2. Parameter boom : False. End TS.
Module W (Z : T0).
  Module Ms : TS.
    Module K : KT. Definition f : (nat -> nat) -> nat -> nat := Impl0.f. End K.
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
  End Ms.
End W.
Module R := W A.
Definition f185 : nat := match R.Ms.boom return nat with end.
Print Assumptions f185.
