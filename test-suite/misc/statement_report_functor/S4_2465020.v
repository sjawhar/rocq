(* Row F210 (s) of misc/statement_report_functor.sh, in the library
   T.S4_2465020: the shape S4_2465020 of the generated comparison
   (gen_shapes.py, depth 4). In the unsealed M4, M1 : MTS0 := Id1 M0 for the
   declared M0, M2 := M1.Sub0 is an alias of a submodule of that identity
   application, and Sub4 := Gd3 M2 applies the declared functor Gd3, whose
   result type gives p3 a type that names the parameter's x0. That reference
   is read as M4.M2.x0, the argument M2's own field; M2's alias leads to
   M4.M1.Sub0, and M1's identity application leads to M4.M0, so the one
   declaration is reached under two names that an alias and an identity
   application link, M4.M1.Sub0.x0 and its target M4.M0.Sub0.x0. The report
   names it once, under the target T.S4_2465020.M4.M0.Sub0.x0, with
   T.S4_2465020.M4.Sub4.p3, where Print Assumptions names it under
   T.S4_2465020.M4.M1.Sub0.x0, as on F37. The tested patch read the two names
   as two declarations and named both; this round resolves aliases and
   identity applications, of any number of links, so the report names it
   once (dispatch://BET-1404: defect A through a second link). *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Id1 (X1 : MTS0) := X1.
Module Type FG3 (A3 : MT0). Parameter p3 : (fun _ : nat => nat) A3.x0. End FG3.
Declare Module Gd3 : FG3.
Module Type MT3. Parameter p3 : nat. End MT3.
Module Type MT4. Declare Module Sub4 : MT3. End MT4.
Module M4.
  Module Hid4.
    Axiom ax4 : nat.
    Definition h4 := ax4 + 0.
  End Hid4.
  Declare Module M0 : MTS0.
  Module M1 : MTS0 := Id1 M0.
  Module M2 := M1.Sub0.
  Module Sub4 := Gd3 M2.
End M4.
Definition s := M4.Sub4.p3.
Print Assumptions s.
