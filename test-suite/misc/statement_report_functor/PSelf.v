(* Row F99 (fq) of misc/statement_report_functor.sh, in the library
   T.PSelf: a sealed application Rq : T1 := Gq Ma of a functor declared with
   Declare Module whose result type names a field of its own, q, which T1
   hides. The report names T.PSelf.Rq.p, T.PSelf.Rq.q and T.PSelf.Ma.ax, as
   Print Assumptions does: Gq's path is mapped to Rq's. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FGq (A : T0).
  Parameter q : (fun _ : nat => nat) A.x.
  Parameter p : (fun _ : nat => nat) q.
End FGq.
Declare Module Gq : FGq.
Module Type T1. Parameter p : nat. End T1.
Module Ma. Axiom ax : nat. Definition x := ax + 0. End Ma.
Module Rq : T1 := Gq Ma.
Definition fq := Rq.p.
Print Assumptions fq.
