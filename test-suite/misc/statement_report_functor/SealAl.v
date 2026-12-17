(* Row F174 (pl) of misc/statement_report_functor.sh, in the library
   T.SealAl: in Outer's body, K sealed by KT holds L := N, N the body's own
   unsealed module with g := 0; KT gives L the type GT, whose g is
   (fun _ => 0) ax. t in Outer's body, outside K, names K.L.g, so it was
   typed against KT: the report names T.SealAl.ax, as Print Assumptions
   does. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type GT. Definition g : nat := (fun _ : nat => 0) ax. End GT.
Module Type KT. Declare Module L : GT. End KT.
Module Type TS. Declare Module K : KT. Parameter t : nat. End TS.
Module Outer (Y : T0) : TS.
  Module N. Definition g : nat := 0. End N.
  Module K : KT. Module L := N. End K.
  Definition t : nat := K.L.g.
End Outer.
Module O1 := Outer A.
Definition pl := O1.t.
Print Assumptions pl.
