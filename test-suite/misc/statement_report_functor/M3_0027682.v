(* Row F118 of misc/statement_report_functor.sh, in the library
   T.M3_0027682: the shape M3_0027682 of the generated comparison
   (gen_shapes.py), below this comment as the generator writes it. In the
   sealed M3, Sub3 := F2 M1 applies F2 to M1, an alias of M0, which TM0
   seals with the manifest definition x0 := 0 while M0's implementation of
   x0 reads the axiom ax0. F2's body reads X2.x0 through its parameter bound
   to M1, so the reading goes through the application Sub3 := F2 M1: it reads
   the implementation behind that manifest and names T.M3_0027682.M3.M0.ax0,
   resolving the alias M1 to M0 (F37's class); Print Assumptions names it
   under M1, T.M3_0027682.M3.M1.ax0 (the pa_pin). *)
Set Printing Fully Qualified.
Module Type TM0. Definition x0 : nat := 0. End TM0.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (X2 : TM0).
  Definition x2 := X2.x0.
End F2.
Module Type MT3. Declare Module Sub3 : MT2. End MT3.
Module M3 : MT3.
  Module Hid3.
    Axiom ax3 : nat.
    Definition h3 := ax3 + 0.
  End Hid3.
  Module M0 : TM0.
    Axiom ax0 : nat.
    Definition x0 := (fun _ : nat => 0) ax0.
  End M0.
  Module M1 := M0.
  Module Sub3 := F2 M1.
End M3.
Definition s := M3.Sub3.x2.
Print Assumptions s.
