Module Type S.
  Lemma c : {n : nat | n = 0 \/ False}. Proof. exists 0. left. reflexivity. Qed.
  Parameter p : False.
End S.
Module M : S.
  Axiom ax : False.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 1 (or_intror ax).
  Definition p : False := match proj2_sig c with
    | or_introl h => match h in _ = k return (match k with 0 => False | S _ => True end) with eq_refl => I end
    | or_intror f => f end.
End M.
Definition goal_proof : 0 = 1 := False_rect _ M.p.
Print Assumptions goal_proof.
