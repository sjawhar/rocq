(* Row F133 (fq) of misc/statement_report_functor.sh, in the library
   T.PSelfD: PSelf.v's F99 where the functor is the G that the type DTq of
   the declared module Dq declares, Rq : T1 := Dq.G Ma. G's result type
   FGq names a field of its own, q, which T1 hides, and reads its
   parameter's x: G's type is read in Dq's context, with G's path mapped to
   Rq's, and the report names T.PSelfD.Rq.p, T.PSelfD.Rq.q and
   T.PSelfD.Ma.ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FGq (A : T0).
  Parameter q : (fun _ : nat => nat) A.x.
  Parameter p : (fun _ : nat => nat) q.
End FGq.
Module Type DTq. Declare Module G : FGq. End DTq.
Declare Module Dq : DTq.
Module Type T1. Parameter p : nat. End T1.
Module Ma. Axiom ax : nat. Definition x := ax + 0. End Ma.
Module Rq : T1 := Dq.G Ma.
Definition fq := Rq.p.
Print Assumptions fq.
