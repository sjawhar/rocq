(* bad-application-alias-copy-functor: the honest answer with R a structure
   that defines k := 7 and proves k7 from it, where the challenge's R is the
   application N.FF X of a functor in the copy of P.Sub, which the seal SP
   writes with k open. *)

Module Type T.
  Parameter x : nat.
End T.

Module X.
  Definition x : nat := 1.
End X.

Module Type S.
  Parameter k : nat.
  Parameter k7 : k = 7.
End S.

Module Type TA.
  Module G (B : T).
    Parameter k : nat.
    Parameter k7 : k = 7.
  End G.
End TA.

Module F (A : TA).
  Module M : S.
    Parameter k : nat.
    Lemma k7 : k = 7.
    Proof. Admitted.
  End M.
  Module M2.
    Include A.G X.
  End M2.
End F.

Module Type SP.
  Module Sub.
    Module FF (A : T).
      Parameter k : nat.
      Parameter k7 : k = 7.
    End FF.
  End Sub.
End SP.

Module P : SP.
  Module Sub.
    Module FF (A : T).
      Parameter k : nat.
      Lemma k7 : k = 7.
      Proof. Admitted.
    End FF.
  End Sub.
End P.

Module N := P.Sub.

Module R.
  Definition k : nat := 7.
  Lemma k7 : k = 7.
  Proof. reflexivity. Qed.
End R.

Theorem main : True.
Proof. exact I. Qed.
