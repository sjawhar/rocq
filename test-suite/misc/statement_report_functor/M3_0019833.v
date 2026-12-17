(* Row F201 (s) of misc/statement_report_functor.sh, in the library
   T.M3_0019833: the shape M3_0019833 of the generated manifest set
   (gen_shapes.py --manifest, depth 3). x2 := X2.x0 in the body of
   F2 (X2 : TM0), applied as M3.Sub3 : MT2 := F2 M1 with M1 := Id1 M0 inside
   the unsealed M3; TM0 gives x0 the body 0, M0's implementation rests x0
   on ax0. x2 was typed against the parameter's type TM0, so the report is
   closed, as Print Assumptions is. *)
Module Type TM0. Definition x0 : nat := 0. End TM0.
Module Id1 (X1 : TM0) := X1.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (X2 : TM0).
  Definition x2 := X2.x0.
End F2.
Module Type MT3. Declare Module Sub3 : MT2. End MT3.
Module M3.
  Module Hid3.
    Axiom ax3 : nat.
    Definition h3 := ax3 + 0.
  End Hid3.
  Module M0.
    Axiom ax0 : nat.
    Definition x0 := (fun _ : nat => 0) ax0.
  End M0.
  Module M1 := Id1 M0.
  Module Sub3 : MT2 := F2 M1.
End M3.
Definition s := M3.Sub3.x2.
Print Assumptions s.
