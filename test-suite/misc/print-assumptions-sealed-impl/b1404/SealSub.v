(* Row F173 (ps) of misc/statement_report_functor.sh, in the library
   T.SealSub: a module K sealed by KT inside Outer's body; u in K's own
   submodule N names K's g, which K defines as 0 and KT as
   (fun _ => 0) ax. u lies inside K, so it was typed against K's
   implementation: the report is closed, where Print Assumptions names
   T.SealSub.ax (pinned). This is F51's class from inside, as F172 is. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type KT. Definition g : nat := (fun _ : nat => 0) ax. Parameter t : nat. End KT.
Module Type TS. Declare Module K : KT. End TS.
Module Outer (Y : T0) : TS.
  Module K : KT.
    Definition g : nat := 0.
    Module N. Definition u : nat := g. End N.
    Definition t : nat := N.u.
  End K.
End Outer.
Module O1 := Outer A.
Definition ps := O1.K.t.
Print Assumptions ps.
