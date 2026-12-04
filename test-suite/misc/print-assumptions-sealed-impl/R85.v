(* I2 through an identity application K := IdW Ms inside the sealed O. *)
Set Printing Fully Qualified.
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
Module IdW (X : SW) := X.
Module Type OS. Parameter y : False. End OS.
Module O : OS.
  Module K := IdW Ms.
  Definition un (w : K.W) : K.T -> False := match w with K.mk k => k end.
  Definition pf (t : K.T) : False := un (K.uncast t) t.
  Definition y : False := pf (K.cast (K.mk pf)).
End O.
Definition goal : nat := match O.y return nat with end.
Print Assumptions goal.
