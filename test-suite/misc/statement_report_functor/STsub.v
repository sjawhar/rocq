(* Row F266 (g) of misc/statement_report_functor.sh, library T.STsub: the
   manifest set's shape M2_0003522, the survivor the break pass found for the
   mutant STsplit (dispatch://BET-1404). F2 reads its argument's Sub1.x0
   through the parameter X2 : MT1; the argument M1 is a plain structure whose
   Sub1 is sealed by TM0, which gives x0 the body 0, while M1.Sub1's own
   implementation defines x0 from the axiom ax0. The report reads M1.Sub1's
   implementation and names T.STsub.M1.Sub1.ax0, where Print Assumptions,
   reading TM0's x0 := 0, is closed (pinned): the Structure arm of the
   parameter branch, which the mutant splits. *)
Set Printing Fully Qualified.
Module Type TM0. Definition x0 : nat := 0. End TM0.
Module Type MT1. Declare Module Sub1 : TM0. End MT1.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (X2 : MT1).
  Definition x2 := X2.Sub1.x0.
End F2.
Module M1.
  Module Sub1 : TM0.
    Axiom ax0 : nat.
    Definition x0 := (fun _ : nat => 0) ax0.
  End Sub1.
End M1.
Module M2 := F2 M1.
Definition g := M2.x2.
Print Assumptions g.
