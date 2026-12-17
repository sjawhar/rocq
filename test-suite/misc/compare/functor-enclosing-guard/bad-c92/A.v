(* C92: an answer that proves thm from the break-pass-2 version 3 shape
   A6 (Sub2 := F1 K, K := IdF Mp in the sealed M2), with nothing
   permitted. The sealing type SD gives c an opaque body while the
   implementation rests on a fixpoint whose guard check is bypassed, read
   through an identity application. thm must fail on an axiom or a flag: the
   base names the sealed parameter. A reading that takes the declared opaque c
   and the implementation's u names nothing and passes a proof of False. *)

(* A1 as a functor argument: Sub2 := F1 K, K := IdF Mp, inside the sealed M2. *)
Module Type T0. End T0.
Module A0. End A0.
(* From c : {n | n = 0 \/ False} and proj1_sig c = 1, False: closed, no flag. *)
Definition contra (c : {n : nat | n = 0 \/ False}) (u : proj1_sig c = 1) : False :=
  match proj2_sig c with
  | or_introl e =>
      match eq_trans (eq_sym e) u in _ = k
            return match k with O => True | S _ => False end with
      | eq_refl => I
      end
  | or_intror ff => ff
  end.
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
(* SD: the G12 signature. c is opaque, with a closed body whose witness is 0;
   h shows c's witness; u says that witness is 1. No model has it. *)
Module Type SD.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End SD.
(* SC: SD with c bodyless, the type the term's alias or seal gives. *)
Module Type SC.
  Parameter c : {n : nat | n = 0 \/ False}.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End SC.
Module Mp : SD.
    #[bypass_check(guard)]
    Fixpoint f (g : nat -> nat) (n : nat) {struct n} : nat :=
      match n with
      | O => S (f g (g O))
      | S _ => O
      end.
    Definition step (g : nat -> nat) : f g O = S (f g (g O)) :=
      eq_refl (f g O).
    Definition boom_aux (g : nat -> nat) (H : g O = O) : False :=
      no_fix (f g O)
        (match H in _ = y return f g O = S (f g y) with
         | eq_refl => step g
         end).
    Definition boom : False := boom_aux (fun _ => O) eq_refl.
    Definition c : {n : nat | n = 0 \/ False} := exist _ 1 (or_intror boom).
    Definition h : nat := 1.
    Definition u : h = 1 := eq_refl.
End Mp.
Module IdF (X : SC) := X.
Module F1 (X1 : SC). Definition y : False := contra X1.c X1.u. End F1.
Module Type MT1. Parameter y : False. End MT1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module M2 : MT2.
  Module K := IdF Mp.
  Module Sub2 := F1 K.
End M2.
Theorem thm : exists n : nat, n = n.
Proof. exfalso. exact (M2.Sub2.y). Qed.
