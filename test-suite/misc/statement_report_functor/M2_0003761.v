(* Row F202 (s) of misc/statement_report_functor.sh, in the library
   T.M2_0003761: the shape M2_0003761 of the generated manifest set
   (gen_shapes.py --manifest, depth 2). x2 := X2.x0 in the body of
   F2 (X2 : TM0), applied as M2 : MT2 := F2 M1 with M1 := M0 an alias of the
   plain M0 whose x0 rests on ax0. The reference M1.x0, read through F2's
   parameter, takes the argument M1's own declaration: the alias reads its
   target M0's declaration, a plain body, so the report names
   T.M2_0003761.M0.ax0, as Print Assumptions does. TM0's manifest x0 := 0 is
   the parameter's type, not the argument's, and is not read. *)
Set Printing Fully Qualified.
Module Type TM0. Definition x0 : nat := 0. End TM0.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (X2 : TM0).
  Definition x2 := X2.x0.
End F2.
Module M0.
  Axiom ax0 : nat.
  Definition x0 := (fun _ : nat => 0) ax0.
End M0.
Module M1 := M0.
Module M2 : MT2 := F2 M1.
Definition s := M2.x2.
Print Assumptions s.
