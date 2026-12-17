(* Row Y8, compiled with -noinit and forged with cacheseen_acyclic:
   B.K := B, with K's type and resolver kept, as on K8b.
   The library is built to be read this way: Trigger's identity
   application answers R.Inner. Its diagnostic follow-up asks algebraic
   R.Inner, hence fields_of_mp R. R's identity application answers
   B.K.K.A; chain_source's lookup asks for B.K.K's fields and meets its
   same-module refusal while still returning R's fields. A later ordinary
   read needs those fields again. Row Y8 (table_replay_row) requires only
   this of the path: each debug run prints a walk line of Trigger before
   the same-module refusal line of B.K.K, and a walk or held line of R. *)
Module Type LT. Definition c : Type := Prop. End LT.
Module Leaf : LT. Definition c : Type := Prop. End Leaf.
Module Type AT.
  Definition q : Type := Prop.
  Module Inner : LT := Leaf.
End AT.
Module Z : AT.
  Definition q : Type := Prop.
  Module Inner : LT := Leaf.
End Z.
Module Q : AT := Z.
Module Type KT. Module K. Module A : AT := Q. End K. End KT.
Module Placeholder. Module K. Module A : AT := Q. End K. End Placeholder.
Module B. Module K : KT := Placeholder. End B.
Module Id (X : AT) : AT := X.
Module R := Id B.K.K.A.
Module IdLeaf (X : LT) : LT := X.
Module Trigger := IdLeaf R.Inner.
Definition read_at : Type := Trigger.c.
Definition read_ba : Type := R.q.
Definition s : Type := (fun (_ _ : Type) => Prop) read_at read_ba.
