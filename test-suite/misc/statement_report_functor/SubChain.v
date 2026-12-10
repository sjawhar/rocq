(* Row F198 (pq) of misc/statement_report_functor.sh, in the library
   T.SubChain: F150's layout. y in Ms.Sub, read at R.Sub := X in
   R := F Ms.Sub, names Ms.g, whose body names K.h for K sealed by KT in Ms;
   KT gives h a body that rests on ax, K's implementation gives it 0. g is a
   term of Ms, read where no application is read, so its reference K.h
   keeps the implementation view: the report is closed, as Print
   Assumptions is. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type KT. Definition h : nat := (fun _ : nat => 0) ax. End KT.
Module Type S0. Parameter y : nat. End S0.
Module Type TS. Declare Module Sub : S0. End TS.
Module Ms : TS.
  Module K : KT. Definition h : nat := 0. End K.
  Definition g : nat := K.h.
  Module Sub. Definition y : nat := g. End Sub.
End Ms.
Module Type FR. Declare Module Sub : S0. End FR.
Module F (X : S0) : FR. Module Sub := X. End F.
Module R := F Ms.Sub.
Definition pq := R.Sub.y.
Print Assumptions pq.
