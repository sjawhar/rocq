(* Row F147 (s4) of misc/statement_report_functor.sh, in the library
   T.PTie4: F117's shape (S4_29218047.v) read through two sealed aliases M3
   and M3b of M2, so that the parameter p1 of the application R1 in F1's
   body and the fixpoint g0 whose guard check is bypassed are reached under
   several names, none of them, for p1, its canonical name. The report
   names each declaration once: p1 under the first of its names by user
   order, T.PTie4.M4.R1.p1, and the flag on g0 under its canonical name,
   T.PTie4.M2.M0.g0, where Print Assumptions names every name. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type FG1 (A1 : MT0). Parameter p1 : (fun _ : nat => nat) A1.x0. End FG1.
Declare Module Gd1 : FG1.
Module Type MT1. Parameter x1 : nat. End MT1.
Module F1 (G1 : FG1) (X1 : MT0).
  Module R1 := G1 X1.
  Definition x1 := R1.p1.
End F1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module M2.
  Module M0.
    #[bypass_check(guard)] Fixpoint g0 (n : nat) : nat := g0 n.
    Definition x0 := g0 0.
  End M0.
  Module Sub2 := F1 Gd1 M0.
End M2.
Module M3 : MT2 := M2.
Module M3b : MT2 := M2.
Module M4 : MT1 := M3.Sub2.
Module M4b : MT1 := M3b.Sub2.
Definition s4 := M4.x1 + M4b.x1.
Print Assumptions s4.
