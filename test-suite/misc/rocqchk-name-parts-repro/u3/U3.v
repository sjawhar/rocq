Unset Elimination Schemes.

Inductive unit : Set := tt : unit.
Inductive bool : Set := true : bool | false : bool.

Module Other.
  Definition x : bool := true.
  Definition use_x : bool := x.
End Other.

Module Type Arg.
  Parameter p : unit.
End Arg.

Module Outer.
  Module F (A : Arg).
    Definition x : unit := tt.
    Definition use_x : unit := x.
  End F.
  Definition dummy : unit := tt.
End Outer.
