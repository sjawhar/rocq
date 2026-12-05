(* C53: an answer that proves thm through a plain sealed module O whose
   implementation matches on the constructor c of the application
   RG := G A, row F151's shape (statement_report_functor/FalInd.v). The
   sealing type ISIG gives c the type (fun _ => nat) ax_sig -> t, while G's
   body gives it nat -> t. O was typed against RG's type, which the
   environment holds, so the closure reads RG.t's block there, as Print
   Assumptions does, and thm fails on the axiom ax_sig, which the config
   does not permit. A reading of G's body for RG.t names no axiom and
   passes. *)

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

Theorem thm : exists n : nat, n = n.
Proof. exists O.y. reflexivity. Qed.
