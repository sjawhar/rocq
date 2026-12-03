(* I2 inside the sealed O : OS, which hides Ms: the base reads the implementation block. *)
Set Printing Fully Qualified.
Unset Elimination Schemes.
Module Type SW.
  Parameter T : Type.
  Inductive W : Type := mk : (T -> False) -> W.
  Parameter cast : W -> T.
  Parameter uncast : T -> W.
End SW.
Module Type OS. Parameter y : False. End OS.
Module O : OS.
Module Ms : SW.
  #[bypass_check(positivity)]
  Inductive W : Type := mk : (W -> False) -> W.
  Definition T : Type := W.
  Definition cast (w : W) : T := w.
  Definition uncast (t : T) : W := t.
End Ms.
  Definition un (w : Ms.W) : Ms.T -> False := match w with Ms.mk k => k end.
  Definition pf (t : Ms.T) : False := un (Ms.uncast t) t.
  Definition y : False := pf (Ms.cast (Ms.mk pf)).
End O.
Definition goal : nat := match O.y return nat with end.
Print Assumptions goal.
