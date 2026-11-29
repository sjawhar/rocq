Unset Elimination Schemes.
Declare ML Module "rocq-runtime.plugins.ltac".
Set Default Proof Mode "Classic".

Inductive unit : Set := tt : unit.
Inductive pair (A B : Set) : Set :=
| mkpair : forall (_ : A) (_ : B), pair A B.

Definition d : unit := tt.
Definition c : unit := tt.
Definition use_c : unit := c.

Lemma target : pair unit unit.
Proof.
  exact (mkpair unit unit d d).
Qed.
