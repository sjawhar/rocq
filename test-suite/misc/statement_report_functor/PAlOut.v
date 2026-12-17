(* Rows F128 (f5) and F129 (f5b) of misc/statement_report_functor.sh, in
   the library T.PAlOut: the sealed alias C5 of the module Sub of the
   application R5 := F5 Mq, where F5's body defines Sub as an alias of its
   parameter, so that the chain of aliases leads to the argument Mq, outside
   every application (F128), and the same through one more alias,
   B5 := R5.Sub (F129). Mq's x is Nn.w, which Nn's type TN defines as 0
   while Nn's implementation reads the axiom ax. The module is read through
   the application, each link of the chain followed, so Nn.w is read as its
   public declaration gives it: the report is closed, as Print Assumptions
   is. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type TN. Definition w : nat := 0. End TN.
Module Nn : TN. Axiom ax : nat. Definition w := (fun _ : nat => 0) ax. End Nn.
Module Mq. Definition x := Nn.w. End Mq.
Module F5 (A : T0). Module Sub := A. End F5.
Module R5 := F5 Mq.
Module C5 : T0 := R5.Sub.
Definition f5 := C5.x.
Print Assumptions f5.
Module B5 := R5.Sub.
Module C5b : T0 := B5.
Definition f5b := C5b.x.
Print Assumptions f5b.
