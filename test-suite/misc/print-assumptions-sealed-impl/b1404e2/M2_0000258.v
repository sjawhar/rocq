(* Row F209 (s) of misc/statement_report_functor.sh, in the library
   T.M2_0000258: the shape M2_0000258 of the generated manifest set
   (gen_shapes.py --manifest, depth 2). x1 := X1.x0 in the body of
   F1 (X1 : TM0), applied as Sub2 := F1 M0 inside the sealed M2 : MT2 to the
   argument M0 : TM0. The reference M0.x0, read through F1's parameter, takes
   the argument M0's own declaration: its seal TM0 gives x0 := 0, a manifest
   definition, so the report is closed. M0's implementation gives x0 a body
   that rests on ax0, which MT2 hides, so Print Assumptions names
   T.M2_0000258.M2.M0.ax0; the report reads the argument's public
   declaration, not its implementation, so it names none. *)
Set Printing Fully Qualified.
Module Type TM0. Definition x0 : nat := 0. End TM0.
Module Type MT1. Parameter x1 : nat. End MT1.
Module F1 (X1 : TM0).
  Definition x1 := X1.x0.
End F1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module M2 : MT2.
  Module M0 : TM0.
    Axiom ax0 : nat.
    Definition x0 := (fun _ : nat => 0) ax0.
  End M0.
  Module Sub2 := F1 M0.
End M2.
Definition s := M2.Sub2.x1.
Print Assumptions s.
