(* C48: thm through Pre.Shared.R.p, which R's type leaves without a body
   and F's body defines as c, the field of R that the config permits to
   thm, which R's type hides, so that the environment does not declare it.
   The -compare stop at R.c takes c's declaration as the closure reads it,
   without its body, an axiom, and its type. That node keeps the references
   its declaration's view gives them: the rule that a term of a functor's
   body reads its argument's public declaration does not touch the stop
   (dispatch://BET-1404/comment/dd990b07-7daf-44ea-943c-acb07d8d0245), so
   c's type reads the argument Mm's implementation of x, and thm fails on
   the axiom Pre.Shared.Mm.ax, where Print Assumptions of thm is closed. *)

Require Pre.Shared.

Theorem thm : exists n : nat, n = n.
Proof. exists Pre.Shared.R.p. reflexivity. Qed.
Print Assumptions thm.
