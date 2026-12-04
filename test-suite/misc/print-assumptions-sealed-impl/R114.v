Set Printing Fully Qualified.
Set Default Timeout 60.
(* P85's layout (N2.v) with a second module Ms2 : SW whose block W is bypassed the same way: K := IdW Ms2 in the
   sealed O, and O's y uses both K (Ms2's block) and Ms (Ms's block), so Ms2.W (read through K) and Ms.W are two
   different blocks with the label W, and both must print. *)
Unset Elimination Schemes.
Module Type SW.
  Parameter T : Type.
  Inductive W : Type := mk : (T -> False) -> W.
  Parameter cast : W -> T.
  Parameter uncast : T -> W.
End SW.
Module Ms : SW.
  #[bypass_check(positivity)]
  Inductive W : Type := mk : (W -> False) -> W.
  Definition T : Type := W.
  Definition cast (w : W) : T := w.
  Definition uncast (t : T) : W := t.
End Ms.
Module Ms2 : SW.
  #[bypass_check(positivity)]
  Inductive W : Type := mk : (W -> False) -> W.
  Definition T : Type := W.
  Definition cast (w : W) : T := w.
  Definition uncast (t : T) : W := t.
End Ms2.
Module IdW (X : SW) := X.
Module Type OS. Parameter y : False. End OS.
Module O : OS.
  Module K := IdW Ms2.
  Definition un (w : K.W) : K.T -> False := match w with K.mk k => k end.
  Definition pf (t : K.T) : False := un (K.uncast t) t.
  Definition y1 : False := pf (K.cast (K.mk pf)).
  Definition un2 (w : Ms.W) : Ms.T -> False := match w with Ms.mk k => k end.
  Definition pf2 (t : Ms.T) : False := un2 (Ms.uncast t) t.
  Definition y2 : False := pf2 (Ms.cast (Ms.mk pf2)).
  Definition y : False := (fun _ : False => y1) y2.
End O.
Definition goal : nat := match O.y return nat with end.
Print Assumptions goal.
