(* Row F96 of misc/statement_report_functor.sh, in the library
   T.X2_0008993: the shape X2_0008993 of the generated comparison
   (gen_shapes.py --extra), below this comment as the generator writes
   it. M2 : MT2 := D2.G2 M1, G2 declared in the type DT2 of the declared
   module D2, where M1 := Gd1 M0 applies the functor Gd1 declared with
   Declare Module, and p2's type in G2's type rests on M1.p1, whose type
   in Gd1's type rests on M0.x0. The report names T.X2_0008993.M2.p2,
   T.X2_0008993.M1.p1 and T.X2_0008993.M0.ax0, as Print Assumptions
   does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type FG1 (A1 : MT0). Parameter p1 : (fun _ : nat => nat) A1.x0. End FG1.
Declare Module Gd1 : FG1.
Module Type MT1. Parameter p1 : nat. End MT1.
Module Type FG2 (A2 : MT1). Parameter p2 : (fun _ : nat => nat) A2.p1. End FG2.
Module Type DT2. Declare Module G2 : FG2. End DT2.
Declare Module D2 : DT2.
Module Type MT2. Parameter p2 : nat. End MT2.
Module M0.
  Axiom ax0 : nat.
  Definition x0 := ax0 + 0.
End M0.
Module M1 := Gd1 M0.
Module M2 : MT2 := D2.G2 M1.
Definition s := M2.p2.
Print Assumptions s.
