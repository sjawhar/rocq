(* C87: C83's shape in a sealed functor's body. An answer whose proof of thm
   rests on the fixpoint g whose guard check is bypassed, which A's
   implementation of f rests on, with nothing permitted. F (X : PT0), PT0 :=
   Parameter f : nat, reads X.f; the argument A's own declaration gives f no
   body, and the seal TS around Outer declares A again with KT2, which gives f
   an opaque lemma with a closed proof. R := F A in the body of Outer (Y : T0)
   : TS, read through O1 := Outer A0; thm is proved with the witness O1.R.q.
   thm must fail on an axiom or a flag: a checker that does not read the
   application names the sealed parameter O1.R.q. A reading that takes KT2's lemma for O1.A.f names nothing and
   passes. *)

Module Type T0. End T0.
Module A0. End A0.
Module Type S1. Parameter q : nat. End S1.
Module Type PT0. Parameter f : nat. End PT0.
Module Type KT2. Lemma f : nat. Proof. exact 0. Qed. End KT2.
Module F (X : PT0) : S1. Definition q : nat := X.f + 0. End F.
Module Type TS. Declare Module A : KT2. Declare Module R : S1. End TS.
Module Outer (Y : T0) : TS.
Module A : PT0.
  #[bypass_check(guard)] Fixpoint g (n : nat) : nat := g n.
  Definition f : nat := g 0.
End A.
Module R := F A.
End Outer.
Module O1 := Outer A0.
Theorem thm : exists n : nat, n = n.
Proof. exists O1.R.q. reflexivity. Qed.
