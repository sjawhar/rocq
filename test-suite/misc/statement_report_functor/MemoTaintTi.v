Inductive unit : Set := tt.
Module Type E. End E.
Module E0. End E0.
Module Type FT. Parameter p : unit. End FT.
Module Z : FT. Definition p := tt. End Z.
Module Type ST. Definition c : Type := Prop. End ST.
Module Type BT. Declare Module FF (Y : FT) : ST. End BT.
Module P.
  Module FF (Y : FT) : ST. Definition c : Type := Prop. End FF.
End P.
Module B.
  Module FF (Y : FT) : ST. Definition c : Type := Prop. End FF.
  Module K : BT := P.
End B.
Module R := B.FF Z.
Module Type OUT. Parameter a b : Type. End OUT.
Module F (X : E) : OUT.
  Definition a : Type := R.c.
  Definition b : Type := R.c.
End F.
Module Q := F E0.
Definition read_at : Type := Q.a.
Definition read_ba : Type := Q.b.
