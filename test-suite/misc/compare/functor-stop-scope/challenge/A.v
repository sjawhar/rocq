(* Row C60 of misc/statement_report_functor.sh: thm, to which the config
   permits Top.A.Ms.N.x, the x of a module N sealed by NT in the plain
   sealed module Ms. NT proves x with an opaque lemma that rests on ax2,
   while N's implementation declares x as an axiom; Ms's type declares the
   functor F that Ms defines, and R := Ms.F A lies at the top. *)

Axiom ax2 : nat.
Module Type T0. End T0.
Module A. End A.
Module Type NT. Lemma x : nat. Proof. exact ax2. Qed. End NT.
Module Type FT. Parameter y : nat. End FT.
Module Type MsT.
  Declare Module N : NT.
  Declare Module F (X : T0) : FT.
  Parameter t0 : nat.
End MsT.
Module Ms : MsT.
  Module N : NT. Axiom x : nat. End N.
  Module F (X : T0). Definition y : nat := N.x. End F.
  Definition t0 : nat := N.x.
End Ms.
Module R := Ms.F A.

Theorem thm : exists n : nat, n = n.
Proof.
Admitted.
