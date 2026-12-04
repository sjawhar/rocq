(* Rows F101 (fc) and F104 (fb) of misc/statement_report_functor.sh, in the
   library T.PBody: the argument Mm is sealed by TM, which gives x the
   definition 0, while Mm's implementation of x reads the axiom ax. F's
   body defines p as A.x. A term of F's body was typed against T0, so it
   rests on Mm.x as Mm's public declaration gives it, not on Mm's
   implementation: the report reads Mm.x's public definition, as Print
   Assumptions does, and both statements are closed: the sealed
   Rc : T1 := F Mm (F101) and the unsealed Rb := F Mm (F104). *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Type TM. Definition x : nat := 0. End TM.
Module Mm : TM. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End Mm.
Module F (A : T0). Definition p := A.x. End F.
Module Rb := F Mm.
Definition fb := Rb.p.
Print Assumptions fb.
Module Rc : T1 := F Mm.
Definition fc := Rc.p.
Print Assumptions fc.
