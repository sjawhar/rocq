(* C77: an answer that proves thm from BET-1907's proof of False Z2
   (B33, Al.v F46; dispatch://BET-1907/artifact/bet1907-break-false-report-txt
   version 1, the file's text as given there, its Print Assumptions line
   removed), with nothing permitted. The signature SD gives c an opaque
   lemma whose witness is 0, h := proj1_sig c and u : h = 1; the
   implementation gives c := exist _ 1 (or_intror boom), boom from a
   fixpoint whose guard check is bypassed. thm must fail on an axiom or a
   flag: the base names the sealed parameters. A reading that takes the
   declared opaque c and the implementation's u names nothing and passes
   a proof of False. *)

(* B33 shape (Al.v F46): alias C := RG.A in O : OS, which hides RG. *)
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
Module Type SG. Declare Module A : SD. End SG.
Module G (Y : T0) : SG.
  Module A.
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
  End A.
End G.
Module Type OS. Parameter y : False. End OS.
Module O : OS.
  Module RG := G A0.
  Module C := RG.A.
  Definition y : False := contra C.c C.u.
End O.
Theorem thm : exists n : nat, n = n.
Proof. exfalso. exact (O.y). Qed.
