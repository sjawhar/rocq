Set Printing Fully Qualified.
Set Default Timeout 60.
Axiom ax : nat.
Module Type PT. Definition x0 : nat := 0. End PT.
Module Type ST. Definition x0 : nat := (fun _ : nat => 0) ax. End ST.
Module F (X : PT).
  Definition y : nat := X.x0.
End F.
Module Type MT. Parameter r : nat. End MT.
Module M : MT.
  Module A : ST.
    Definition x0 : nat := 0.
  End A.
  Module R := F A.
  Definition r : nat := R.y.
End M.
Definition s := M.r.
Print Assumptions s.
