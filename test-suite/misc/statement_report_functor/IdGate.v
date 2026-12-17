(* Row F601 (M.x) of misc/statement_report_functor.sh, in the library
   T.IdGate: ColdGate.v (row V9) with Q := Id B, an identity application,
   in place of the alias Q := B. The walk of M stops at D.N, which the
   reading holds as the alias Q.Sub in D's type; the walk of Q, a prefix of
   that alias's target, takes steps, so the alias is not followed and the
   reading keeps fix4's lines. Print Assumptions is closed (pinned). *)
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
Module Id (X : BT) := X.
Module Q := Id B.
Module Type DT. Module N := Q.Sub. End DT.
Declare Module D : DT.
Module M : OT := D.N.
Definition wrapped := M.x.
Print Assumptions M.x.
Print Assumptions wrapped.
