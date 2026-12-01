(* A correct proof of thm whose term names M.A.t. The closure counts M.A.t
   as an axiom, since M.A lies in the sealed M and its implementation cannot
   be read. The config permits Top.A.M.A.t by name, but such an inductive is
   never counted as the task's declaration, and thm fails. *)

Module Type EMPTY.
End EMPTY.

Module Empty.
End Empty.

Module FT (Z : EMPTY).
  Inductive t : Set := tk : t.
End FT.

Module Type ST.
  Inductive t : Set := tk : t.
End ST.

Module Type SM.
  Declare Module A : ST.
End SM.

Module M : SM.
  Module A := FT Empty.
End M.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : M.A.t -> nat) => real_proof) (fun _ => 0)).
Qed.
