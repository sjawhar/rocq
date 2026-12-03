(* Rows F267 (p1) and F268 (p1b) of misc/statement_report_functor.sh, in the
   library T.P1: statements whose closure goes through no functor application.
   A : S seals A with the manifest x := 0, while A's implementation of x reads
   the axiom ax. C : S := A is a sealed alias of A, C2 := A a plain alias;
   neither lies under an application. The report of p1 (through C) and of p1b
   (through C2) reads no implementation behind the manifest x := 0, so each
   names nothing, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type S. Definition x : nat := 0. End S.
Module A : S. Axiom ax : nat. Definition x : nat := (fun _ : nat => 0) ax. End A.
Module C : S := A.
Module C2 := A.
Module Type ST. Parameter q : nat. End ST.
Module M : ST. Definition q := C.x. End M.
Module M2 : ST. Definition q := C2.x. End M2.
Definition p1 := M.q.
Definition p1b := M2.q.
Print Assumptions p1.
Print Assumptions p1b.
