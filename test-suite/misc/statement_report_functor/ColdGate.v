(* Row V9 of misc/statement_report_functor.sh, in the library T.ColdGate:
   M : OT := D.N, where the declared module D's type writes N := Q.Sub,
   Q := B, and B : BT seals Sub, whose signature defines x through the
   external fixpoint G.f, while the implementation's x uses its own f, both
   with their guard check bypassed. No functor application is read. The
   walk of M stops at D.N, which the reading holds as the alias Q.Sub, and
   that alias is followed to B.Sub only where the walk of Q, a prefix of
   it, is known to take no step: the rule resolves Q there, so that the
   lines of M.x do not depend on whether an earlier statement of the
   request (wrapped := M.x) resolved Q. M.x alone, after wrapped, before
   wrapped and twice give the same lines. *)
Set Printing Fully Qualified.
Module G.
  #[bypass_check(guard)] Fixpoint f (n : nat) : nat :=
    match n with O => O | S _ => f n end.
End G.
Module Type OT.
  Lemma f : nat -> nat. Proof. exact (fun n => n). Qed.
  Parameter x : nat.
End OT.
Module Type IT.
  Lemma f : nat -> nat. Proof. exact (fun n => n). Qed.
  Definition x : nat := (fun _ : G.f O = O => O) eq_refl.
End IT.
Module Type BT. Declare Module Sub : IT. End BT.
Module B : BT.
  Module Sub.
    #[bypass_check(guard)] Fixpoint f (n : nat) : nat :=
      match n with O => O | S _ => f n end.
    Definition x : nat := (fun _ : f O = O => O) eq_refl.
  End Sub.
End B.
Module Q := B.
Module Type DT. Module N := Q.Sub. End DT.
Declare Module D : DT.
Module M : OT := D.N.
Definition wrapped := M.x.
Print Assumptions M.x.
Print Assumptions wrapped.
