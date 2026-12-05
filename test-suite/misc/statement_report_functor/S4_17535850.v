(* Row F116 of misc/statement_report_functor.sh, in the library
   T.S4_17535850: the shape S4_17535850 of the generated comparison
   (gen_shapes.py), below this comment as the generator writes it. M4 is a
   sealed identity application of M3, whose Sub3 is an identity
   application of M1 := Gd1 M0, with M0 declared: the type of p1 is read
   under M4's names, through the strengthening of the identity
   application, and under M3's, through the declaration its body leads to.
   The report names each declaration once, under its target's name,
   T.S4_17535850.M3.M0.Sub0.x0 and T.S4_17535850.M3.M1.p1, where Print
   Assumptions names them under the identity applications,
   T.S4_17535850.M4.M0.Sub0.x0 and T.S4_17535850.M4.Sub3.p1, as on F37. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Type FG1 (A1 : MTS0). Parameter p1 : (fun _ : nat => nat) A1.Sub0.x0. End FG1.
Declare Module Gd1 : FG1.
Module Type MT1. Parameter p1 : nat. End MT1.
Module Id2 (X2 : MT1) := X2.
Module Type MT3. Declare Module Sub3 : MT1. End MT3.
Module Id4 (X4 : MT3) := X4.
Module M3.
  Module Hid3.
    Axiom ax3 : nat.
    Definition h3 := ax3 + 0.
  End Hid3.
  Declare Module M0 : MTS0.
  Module M1 := Gd1 M0.
  Module Sub3 : MT1 := Id2 M1.
End M3.
Module M4 : MT3 := Id4 M3.
Definition s := M4.Sub3.p1.
Print Assumptions s.
