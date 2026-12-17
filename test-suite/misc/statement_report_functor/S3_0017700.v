(* Row F200 (s) of misc/statement_report_functor.sh, in the library
   T.S3_0017700: the shape S3_0017700 of the generated comparison
   (gen_shapes.py, depth 3). In the unsealed M3, M1 : MTS0 := Id1 M0 for the
   declared M0, and Sub3 := Gd2 M1 applies the declared functor Gd2, whose
   result type gives p2 a type that names the parameter's Sub0.x0. That
   reference, read as M3.M1.Sub0.x0, was typed against the parameter's type
   MTS0, which leaves x0 without a body, so it is read as M3.M1's own field,
   and the report names it once, T.S3_0017700.M3.M1.Sub0.x0, with
   T.S3_0017700.M3.Sub3.p2, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Id1 (X1 : MTS0) := X1.
Module Type FG2 (A2 : MTS0). Parameter p2 : (fun _ : nat => nat) A2.Sub0.x0. End FG2.
Declare Module Gd2 : FG2.
Module Type MT2. Parameter p2 : nat. End MT2.
Module Type MT3. Declare Module Sub3 : MT2. End MT3.
Module M3.
  Declare Module M0 : MTS0.
  Module M1 : MTS0 := Id1 M0.
  Module Sub3 := Gd2 M1.
End M3.
Definition s := M3.Sub3.p2.
Print Assumptions s.
