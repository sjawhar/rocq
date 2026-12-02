(* bad-declared-implemented-application: the honest answer with D2
   implemented as a structure sealed by S2, whose R is a structure sealed
   by SR, where the challenge declares D2 with S2, which writes R as the
   application G X of the functor G that S2 writes. *)

Module Type T.
  Parameter x : nat.
End T.

Module X.
  Definition x : nat := 1.
End X.

Module Type E.
End E.

Module Type SR.
  Parameter k : nat.
End SR.

Module Type SP.
  Module G (A : E).
    Parameter k : nat.
  End G.
  Module H (A : E).
    Module R := G A.
  End H.
End SP.

Declare Module P : SP.

Module N.
  Module G (A : E).
    Parameter k : nat.
  End G.
  Module H (A : E).
    Module R.
      Parameter k : nat.
    End R.
  End H.
End N.

Module Type S.
  Module G (A : T).
    Parameter k : nat.
  End G.
  Module R : SR.
    Parameter k : nat.
  End R.
End S.

Declare Module D : S.

Module Type S2.
  Module G (A : T).
    Parameter k : nat.
  End G.
  Module R := G X.
End S2.

Module D2 : S2.
  Module G (A : T).
    Parameter k : nat.
  End G.
  Module R : SR.
    Parameter k : nat.
  End R.
End D2.

Theorem main : True.
Proof. exact I. Qed.
