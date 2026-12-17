(* C60, the honest answer: thm through R.y and Ms.t0, each defined as
   Ms.N.x, which the config permits to thm. The term y of F's body, read
   through R, names Ms.N.x across the seal of N in Ms, which encloses F's
   declaration, so the closure reaches Ms.N.x in the declaration in scope,
   NT's; t0 names it in Ms's implementation. The -compare stop at
   Ms.N.x takes the node of the reading that does not enter functor
   applications in the implementation view in both cases, since that
   reading read every reference of an implementation declaration in that
   view: N's axiom x, which the config permits, so thm passes. A stop that
   asks that reading in the public view where the closure reached Ms.N.x
   in scope takes NT's opaque lemma, whose proof rests on ax2, which the
   config does not permit, and fails. *)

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
Proof. exists (R.y + Ms.t0). reflexivity. Qed.
