(* Rows K8 and K8b of misc/statement_report_functor.sh. K8: compiled with
   -noinit as T.CacheSeen, which this directory's forge.ml rewrites (shape
   cacheseen): B.K := B and Q := B.K.K.A, each keeping its type and
   resolver, so that B.K.K.A's link leads to Q and Q's back to B.K.K.A,
   paths that name each other, and reading B.K.K meets B.K's stored module
   again. K8b: compiled as T.CacheSeenA, forged with B.K := B alone (shape
   cacheseen_acyclic), so that the reading of B.K.K is refused and B.K.K.A's
   link, Q, leads to Z, with no cycle. s and t are the same definition: a
   reading of t after s must meet s's refusal again, whatever s's reading
   kept. c names no constant, so its node reads no other module. *)
Module Type AT.
  Definition c : Type := Prop.
End AT.

Module Z : AT. Definition c : Type := Prop. End Z.
Module Q : AT := Z.

Module Type KT.
  Module K.
    Module A : AT := Q.
  End K.
End KT.

Module Placeholder.
  Module K.
    Module A : AT := Q.
  End K.
End Placeholder.

Module B.
  Module K : KT := Placeholder.
End B.

Definition s : Type := B.K.K.A.c.
Definition t : Type := B.K.K.A.c.
