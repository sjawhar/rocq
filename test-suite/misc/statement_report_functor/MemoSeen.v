Inductive unit : Set := tt.
Axiom ax : unit.
Module Type E. End E.
Module Z. End Z.
Module Type YP. Parameter c : unit. End YP.
Module Type YM. Definition c : unit := ax. End YM.
Module Type JP. Declare Module Y : YP. End JP.
Module Type JM. Declare Module Y : YM. End JM.
Module Type KP.
  Declare Module Y : YP.
  Declare Module K : JP.
End KP.
Module Type KM.
  Declare Module Y : YM.
  Declare Module K : JM.
End KM.
Module Seed.
  Module Y. Definition c : unit := ax. End Y.
  Module K.
    Module Y. Definition c : unit := ax. End Y.
  End K.
End Seed.
Module Type OUT. Parameter a b : unit. End OUT.
Module Type BT.
  Module Y. Definition c : unit := tt. End Y.
  Declare Module K : KP.
  Declare Module R : OUT.
End BT.
Module B : BT.
  Module Y. Definition c : unit := tt. End Y.
  Module K : KM := Seed.
  Module F (X : E) : OUT.
    Definition a : unit := K.Y.c.
    Definition b : unit := K.K.Y.c.
  End F.
  Module R := F Z.
End B.
Definition read_at : unit := B.R.a.
Definition read_ba : unit := B.R.b.
