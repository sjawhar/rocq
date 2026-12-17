(* Row F95 of misc/statement_report_functor.sh, in the library
   T.X2_0000241: the shape X2_0000241 of the generated comparison
   (gen_shapes.py --extra), below this comment as the generator writes
   it. The unsealed Sub2 := D1.G1 M0, G1 declared in the type DT1 of the
   declared module D1, inside the sealed M2 : MT2, whose type gives Sub2
   the type MT1. The report names the parameter T.X2_0000241.M2.Sub2.p1
   and T.X2_0000241.M2.M0.ax0, which its type as G1's type gives it rests
   on, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type FG1 (A1 : MT0). Parameter p1 : (fun _ : nat => nat) A1.x0. End FG1.
Module Type DT1. Declare Module G1 : FG1. End DT1.
Declare Module D1 : DT1.
Module Type MT1. Parameter p1 : nat. End MT1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module M2 : MT2.
  Module M0.
    Axiom ax0 : nat.
    Definition x0 := ax0 + 0.
  End M0.
  Module Sub2 := D1.G1 M0.
End M2.
Definition s := M2.Sub2.p1.
Print Assumptions s.
