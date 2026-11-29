(* The library of misc/rocqchk_resolver_entries.sh, compiled with
   -allow-rewrite-rules, whose delta resolvers forge.ml gives entries. *)

Unset Elimination Schemes.

Inductive unit : Set := tt : unit.
Inductive bool : Set := true : bool | false : bool.

Module Other.
  Definition x : bool := true.
  Definition ghost : unit := tt.
End Other.

Module Type Arg.
  Parameter p : unit.
End Arg.

Module S : Arg.
  Definition p : unit := tt.
End S.

Module Outer.
  Module F (P : Arg).
    Definition x : unit := tt.
  End F.
  Definition dummy : unit := tt.
End Outer.

Module Outer2.
  Module Type U.
  End U.
End Outer2.

Definition real : unit := tt.

Module A.
  Symbol f : forall _ : bool, bool.
  Rewrite Rules r :=
  | f true => false.
End A.

Module C.
  Symbol g : forall _ : bool, bool.
  Rewrite Rules r :=
  | g true => false.
End C.

Module D.
  Definition r : bool := true.
End D.
