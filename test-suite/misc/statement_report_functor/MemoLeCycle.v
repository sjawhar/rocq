Inductive unit : Set := tt.
Axiom ax : unit.
Module Z. Definition z : unit := tt. End Z.
Module Type YT. Definition v : unit := (fun _ : unit => tt) ax. End YT.
Module YImpl. Definition v : unit := tt. End YImpl.
Module Type PT.
  Module Y : YT := YImpl.
  Definition b : unit := Z.z.
End PT.
Module SeedP.
  Module Y : YT := YImpl.
  Definition b : unit := Z.z.
End SeedP.
Module Type DT1.
  Module P : PT := SeedP.
End DT1.
Declare Module D1 : DT1.

Module Type QT.
  Definition a : unit := D1.P.Y.v.
End QT.
Module SeedQ.
  Definition a : unit := D1.P.Y.v.
End SeedQ.
Module Type DT2.
  Module Q : QT := SeedQ.
End DT2.
Declare Module D2 : DT2.

Module Type RPub.
  Parameter a : unit.
End RPub.
Module Id (X : QT) : QT := X.
Module R : RPub := Id D2.Q.

Definition read_at : unit := R.a.
Definition read_ba : unit := D1.P.b.
