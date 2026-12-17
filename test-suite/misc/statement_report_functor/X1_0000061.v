(* Row F93 of misc/statement_report_functor.sh, in the library
   T.X1_0000061: the shape X1_0000061 of the generated comparison
   (gen_shapes.py --extra), below this comment as the generator writes
   it. M1 : MT1 := D1.G1 M0, a sealed application of the functor G1 that
   the type DT1 of the declared module D1 declares, where G1's type FG1
   defines p1 as A1.x0: p1 is read through that definition, so the report
   names T.X1_0000061.M0.ax0 and not M1.p1, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type FG1 (A1 : MT0). Definition p1 : nat := A1.x0. End FG1.
Module Type DT1. Declare Module G1 : FG1. End DT1.
Declare Module D1 : DT1.
Module Type MT1. Parameter p1 : nat. End MT1.
Module M0.
  Axiom ax0 : nat.
  Definition x0 := ax0 + 0.
End M0.
Module M1 : MT1 := D1.G1 M0.
Definition s := M1.p1.
Print Assumptions s.
