(* Row F151 (f151) of misc/statement_report_functor.sh, in the library
   T.FalInd: a plain sealed module O matches on the constructor c of the
   application RG := G A, whose sealing type ISIG gives c the type
   (fun _ => nat) ax_sig -> t while G's body gives it nat -> t. The environment
   holds RG.t as ISIG declares it, and Print Assumptions names T.FalInd.ax_sig,
   as the reading that does not enter functor applications does: the report names it
   too. *)
Set Printing Fully Qualified.
Axiom ax_sig : nat.
Module Type S0. End S0.
Module A. End A.
Module Type ISIG.
  Inductive t : Set := c : (fun _ : nat => nat) ax_sig -> t.
End ISIG.
Module G (X : S0) : ISIG.
  Inductive t : Set := c : nat -> t.
End G.
Module RG := G A.
Module Type OS. Parameter y : nat. End OS.
Module O : OS.
  Definition y : nat := match RG.c 0 with RG.c n => n end.
End O.
Definition f151 : nat := O.y.
Print Assumptions f151.
