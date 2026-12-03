Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type TM0. Definition x0 : nat := 0. End TM0.
Module Id1 (X1 : TM0) := X1.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (X2 : TM0).
  Definition x2 := X2.x0.
End F2.
Module Type MT3. Declare Module Sub3 : MT2. End MT3.
Module M3 : MT3.
  Module Hid3.
    Axiom ax3 : nat.
    Definition h3 := ax3 + 0.
  End Hid3.
  Module M0.
    Axiom ax0 : nat.
    Definition x0 := (fun _ : nat => 0) ax0.
  End M0.
  Module M1 := Id1 M0.
  Module Sub3 : MT2 := F2 M1.
End M3.
Definition s := M3.Sub3.x2.
Print Assumptions s.
