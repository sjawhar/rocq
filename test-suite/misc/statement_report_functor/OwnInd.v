(* Row F171 (pb) of misc/statement_report_functor.sh, in the library
   T.OwnInd: a term of G's body matches on G's own constructor c; the sealing
   type ISIG gives c the type (fun _ => nat) ax_sig -> t, G's body nat -> t.
   y was typed inside G's body (rule 1), so the report is closed, where Print
   Assumptions names T.OwnInd.ax_sig (pinned). *)
Set Printing Fully Qualified.
Axiom ax_sig : nat.
Module Type S0. End S0.
Module A. End A.
Module Type ISIG.
  Inductive t : Set := c : (fun _ : nat => nat) ax_sig -> t.
  Parameter y : nat.
End ISIG.
Module G (X : S0) : ISIG.
  Inductive t : Set := c : nat -> t.
  Definition y : nat := match c 0 with c n => n end.
End G.
Module RG := G A.
Definition pb := RG.y.
Print Assumptions pb.
