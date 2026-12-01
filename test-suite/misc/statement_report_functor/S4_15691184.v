(* Row F212 (s) of misc/statement_report_functor.sh, in the library
   T.S4_15691184: the shape S4_15691184 of the generated comparison
   (gen_shapes.py, depth 4). As F211 (S4_15741362), but M1 := M0 is a plain
   alias of the declared M0, not an identity application, and M3.Sub3 is
   unsealed. s := M4.Sub3.x2 reads, through F2's and Gd2's parameters, the
   field M3.M1.Sub0.x0 that the alias M1 gives; the tested patch read it as
   M3.M1.Sub0.x0 from one view and, through M1's strengthening, as its target
   M3.M0.Sub0.x0 from another, and named both. The report now resolves the
   alias M1 and the outer alias M4, so it names the one declaration once,
   under the target T.S4_15691184.M3.M0.Sub0.x0, with
   T.S4_15691184.M4.Sub3.R2.p2, where Print Assumptions names it under the
   outer alias, T.S4_15691184.M4.M1.Sub0.x0, as on F37. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Type FG2 (A2 : MTS0). Parameter p2 : (fun _ : nat => nat) A2.Sub0.x0. End FG2.
Declare Module Gd2 : FG2.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (G2 : FG2) (X2 : MTS0).
  Module R2 := G2 X2.
  Definition x2 := R2.p2.
End F2.
Module Type MT3. Declare Module Sub3 : MT2. End MT3.
Module M3 : MT3.
  Declare Module M0 : MTS0.
  Module M1 := M0.
  Module Sub3 := F2 Gd2 M1.
End M3.
Module M4 : MT3 := M3.
Definition s := M4.Sub3.x2.
Print Assumptions s.
