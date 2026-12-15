Inductive unit : Set := tt.
Module Type E. End E.
Module A. End A.
Module Z. Definition z : Type := Prop. End Z.
Module Type OUT. Definition x : Type := Z.z. End OUT.
Module Type BT. End BT.
Module SeedB. End SeedB.
Module B.
  Module K : BT := SeedB.
  Module F (X : E).
    Definition x : Type := Z.z.
  End F.
End B.
Module Type MT.
  Module F (X : E).
    Definition x : Type := Z.z.
  End F.
End MT.
Module SeedM.
  Module F (X : E).
    Definition x : Type := Z.z.
  End F.
End SeedM.
Module M : MT := SeedM.
Module Id (Y : MT) := Y.
Module Mi := Id M.
Module Q1 : OUT := Mi.F A.
Module Q2 : OUT := Mi.F A.
Definition read_at : Type := Q1.x.
Definition read_ba : Type := Q2.x.
