(* Row F134 (f5s) of misc/statement_report_functor.sh, in the library
   T.PAlU: PAlOut.v's shape through an unsealed alias, C5u := R5.Sub, read
   in the implementation of the sealed S5, whose x is C5u.x. C5u.x is named
   under C5u, where the module is read through the application R5, while
   its canonical name lies under the argument Mq: Nn.w is read as its
   public declaration gives it, and the report is closed, as Print
   Assumptions is. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type TN. Definition w : nat := 0. End TN.
Module Nn : TN. Axiom ax : nat. Definition w := (fun _ : nat => 0) ax. End Nn.
Module Mq. Definition x := Nn.w. End Mq.
Module F5 (A : T0). Module Sub := A. End F5.
Module R5 := F5 Mq.
Module C5u := R5.Sub.
Module S5 : T0. Definition x := C5u.x. End S5.
Definition f5s := S5.x.
Print Assumptions f5s.
