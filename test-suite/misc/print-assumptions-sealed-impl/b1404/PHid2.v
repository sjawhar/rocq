(* Row F135 (fa) of misc/statement_report_functor.sh, in the library
   T.PHid2: the sealed identity application Ca : T2 := Id2 Ma of a module
   under no application, whose Sub is an alias of its module M0, which Ma's
   type T2 hides; M0's x reads Nn.w, which Nn's type TN defines as 0 while
   Nn's implementation reads the axiom ax. No module on the way is read
   through a functor application, so nothing changes where none is read
   (dispatch://BET-1404/comment/dd990b07-7daf-44ea-943c-acb07d8d0245): Nn.w
   keeps its implementation, and the report names T.PHid2.Nn.ax, where
   Print Assumptions is closed. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T2. Declare Module Sub : T0. End T2.
Module Id2 (X : T2) := X.
Module Type TN. Definition w : nat := 0. End TN.
Module Nn : TN. Axiom ax : nat. Definition w := (fun _ : nat => 0) ax. End Nn.
Module Ma : T2.
  Module M0. Definition z := Nn.w. Definition x := z. End M0.
  Module Sub := M0.
End Ma.
Module Ca : T2 := Id2 Ma.
Definition fa := Ca.Sub.x.
Print Assumptions fa.
