(* Row F170 (pc) of misc/statement_report_functor.sh, in the library
   T.TopZ: F151's match on RG.c moved to the top of the library (z), which
   a plain sealed module's term names. z, a constant of the library itself,
   was typed against RG's public declaration: the report names
   T.TopZ.ax_sig, as Print Assumptions does. *)
Set Printing Fully Qualified.
Axiom ax_sig : nat.
Module Type S0. End S0.
Module A. End A.
Module Type ISIG. Inductive t : Set := c : (fun _ : nat => nat) ax_sig -> t. End ISIG.
Module G (X : S0) : ISIG. Inductive t : Set := c : nat -> t. End G.
Module RG := G A.
Definition z : nat := match RG.c 0 with RG.c n => n end.
Module Type OS. Parameter y : nat. End OS.
Module O : OS. Definition y : nat := z. End O.
Definition pc := O.y.
Print Assumptions pc.
