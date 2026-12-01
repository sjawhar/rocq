(* An inductive under a module that the checker cannot read: the task's M0 :
   SM0 holds A := FT0 Empty0, the application of a functor whose body
   declares the inductive t, and thm is a correct proof whose term names
   M0.A.t. The closure counts M0.A.t as an axiom, since M0.A lies in the
   sealed M0 and cannot be read. The config permits Top.A.M0.A.t by name,
   but such an inductive is never the task's declaration, and thm fails. *)

Require Img.Logic Img.Lib.

Module Type SG.
  Parameter v : nat.
End SG.

Module G : SG.
  Parameter hidden : nat.
  Definition v : nat := 0.
End G.

Module Type EMPTY0.
End EMPTY0.

Module Empty0.
End Empty0.

Module FT0 (Z : EMPTY0).
  Inductive t : Set := tk : t.
End FT0.

Module Type ST0.
  Inductive t : Set := tk : t.
End ST0.

Module Type SM0.
  Declare Module A : ST0.
End SM0.

Module M0 : SM0.
  Module A := FT0 Empty0.
End M0.

Module Type S1.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 0.
End S1.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : M0.A.t -> nat) => real_proof) (fun _ => 0)).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  intros n. reflexivity.
Qed.
