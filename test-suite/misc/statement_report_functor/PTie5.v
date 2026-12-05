(* Rows F148 (s5) and F148b (s5b) of misc/statement_report_functor.sh, in
   the library T.PTie5: PTie4.v's shape through six sealed aliases of M2,
   M3a to M3f: the parameter p1 of the application R1 in F1's body is
   reached under each alias's name, none of them its canonical name. The
   report names it once, under the first of the names it reaches by user
   order: T.PTie5.M4a.R1.p1 for s5, which reads all six, and
   T.PTie5.M4c.R1.p1 for s5b, which reads M4e's and M4c's, in that order,
   where Print Assumptions names every name. *)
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
  Module M0. Definition x0 := 0. End M0.
  Module Sub2 := F1 Gd1 M0.
End M2.
Module M3a : MT2 := M2. Module M4a : MT1 := M3a.Sub2.
Module M3b : MT2 := M2. Module M4b : MT1 := M3b.Sub2.
Module M3c : MT2 := M2. Module M4c : MT1 := M3c.Sub2.
Module M3d : MT2 := M2. Module M4d : MT1 := M3d.Sub2.
Module M3e : MT2 := M2. Module M4e : MT1 := M3e.Sub2.
Module M3f : MT2 := M2. Module M4f : MT1 := M3f.Sub2.
Definition s5 := M4a.x1 + M4b.x1 + M4c.x1 + M4d.x1 + M4e.x1 + M4f.x1.
Print Assumptions s5.
Definition s5b := M4e.x1 + M4c.x1.
Print Assumptions s5b.
