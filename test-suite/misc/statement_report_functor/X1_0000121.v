(* Row F94 of misc/statement_report_functor.sh, in the library
   T.X1_0000121: the shape X1_0000121 of the generated comparison
   (gen_shapes.py --extra), below this comment as the generator writes
   it. The sealed functor H1 applies D1.G1, G1 declared in the type DT1
   of its parameter D1, to M0; the unsealed M1 := H1 D01 binds D1 to the
   declared D01. The report names the parameter T.X1_0000121.M1.p1 and
   T.X1_0000121.M0.ax0, which its type as G1's type gives it rests on, as
   Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type FG1 (A1 : MT0). Parameter p1 : (fun _ : nat => nat) A1.x0. End FG1.
Module Type DT1. Declare Module G1 : FG1. End DT1.
Declare Module D01 : DT1.
Module Type MT1. Parameter p1 : nat. End MT1.
Module M0.
  Axiom ax0 : nat.
  Definition x0 := ax0 + 0.
End M0.
Module H1 (D1 : DT1) : MT1 := D1.G1 M0.
Module M1 := H1 D01.
Definition s := M1.p1.
Print Assumptions s.
