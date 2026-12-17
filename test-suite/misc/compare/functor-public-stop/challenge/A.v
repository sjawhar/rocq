(* Row C48 of misc/statement_report_functor.sh: thm, to which the config
   permits Pre.Shared.R.c, a field of the pre-checked application R that
   R's type hides. *)

Require Pre.Shared.

Theorem thm : exists n : nat, n = n.
Proof.
Admitted.
