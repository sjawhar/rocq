Unset Elimination Schemes.

Inductive unit : Set := tt : unit.

Definition ghost : unit := tt.
Definition use_ghost : unit := ghost.
