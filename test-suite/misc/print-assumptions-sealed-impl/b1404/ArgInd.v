(* Rows F111 (f111) and F112 (f112) of misc/statement_report_functor.sh, in
   the library T.ArgInd: the argument Mi is sealed by ISIG, whose inductive
   t has the constructor c : TT -> t, TT resting on the axiom tax, while Mi's
   implementation of t has c : nat -> t. F's body matches on X.c, typed
   against ISIG's block, so it rests on Mi.t as Mi's public declaration
   gives it, not on Mi's implementation: the report names T.ArgInd.tax, as
   Print Assumptions does, for the sealed Rs : T1 := F Mi (F111) and the
   unsealed Ru := F Mi (F112). *)
Set Printing Fully Qualified.
Axiom tax : nat.
Definition TT : Set := (fun _ : nat => nat) tax.
Module Type ISIG. Inductive t : Set := c : TT -> t. End ISIG.
Module Mi : ISIG. Inductive t : Set := c : nat -> t. End Mi.
Module Type T1. Parameter p : nat. End T1.
Module F (X : ISIG). Definition p : nat := match X.c 0 with X.c n => n end. End F.
Module Rs : T1 := F Mi.
Definition f111 := Rs.p.
Print Assumptions f111.
Module Ru := F Mi.
Definition f112 := Ru.p.
Print Assumptions f112.
