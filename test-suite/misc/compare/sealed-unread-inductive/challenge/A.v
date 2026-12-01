(* An inductive under a module that the checker cannot read. The task's
   sealed M holds A := FT Empty, the application of a functor whose body
   declares the inductive t, and the config permits Top.A.M.A.t by name. The
   checker cannot read the implementation of an application of a functor
   whose body is not a module path, so the closure counts M.A.t as an axiom,
   and such an inductive is never counted as the task's declaration
   (bad-unread-inductive). *)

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

Theorem thm : forall n : nat, n + 0 = n.
Proof.
Admitted.
