(* Mp : SDk (SD with k := proj2_sig c). W1 with the client reaching c only through a transparent field k of SCk: k := proj2_sig c, with c the wrapper. *)
Set Printing Fully Qualified.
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
Module Type SDk.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition k : proj1_sig c = 0 \/ False := proj2_sig c.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End SDk.
Module Mp : SDk.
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
    Definition k : proj1_sig c = 0 \/ False := proj2_sig c.
    Definition h : nat := 1.
    Definition u : h = 1 := eq_refl.
End Mp.
Module Type SCk.
  Definition c : {n : nat | n = 0 \/ False} := (fun x : {n : nat | n = 0 \/ False} => x) Mp.c.
  Definition k : proj1_sig c = 0 \/ False := proj2_sig c.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End SCk.
Definition contrak (h : nat) (k : h = 0 \/ False) (u : h = 1) : False :=
  match k with
  | or_introl e =>
      match eq_trans (eq_sym e) u in _ = n
            return match n with O => True | S _ => False end with
      | eq_refl => I
      end
  | or_intror ff => ff
  end.
Module Type OS. Parameter y : False. End OS.
Module O : OS.
  Module K : SCk := Mp.
  Definition y : False := contrak K.h K.k K.u.
End O.
Definition goal : nat := match O.y return nat with end.
Print Assumptions goal.
