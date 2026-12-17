(* Row V23 of misc/statement_report_functor.sh, compiled with -noinit as
   T.NoneStack, then forged by this directory's forge.ml (shape none-stack):
   Z := SeedZ becomes Z := D.P, Q := SeedQ becomes Q := Z.X, and the functor
   alias P : PF := FSeed in D's type becomes P := Q.K; each keeps its type.
   Read while Q's fields are computed, Z has no fields: the end of D.P's
   alias chain, Q.K, is being computed, and D.P's own type is a functor's.
   Read with nothing computed, the chain D.P, Q.K, Closed gives Z Closed's
   c, which has a body. read_ba names Z.c at the root, so the check of
   whether Z is read through an application follows D.P to Q.K and computes
   Q, and Z under it, before Z.c is read; read_at names Z.c in F's body,
   read through R := F E0, which reads Z.c first. Both are closed. *)
Module Type E. End E.
Module E0. End E0.
Module Type S. Parameter c : Type. End S.
Module Closed : S. Definition c : Type := Prop. End Closed.
Module Type PF (U : E). End PF.
Module FSeed (U : E). End FSeed.
Module Type DT. Module P : PF := FSeed. End DT.
Declare Module D : DT.
Module Type AT.
  Parameter c : Type.
  Declare Module X (U : E) : E.
End AT.
Module SeedZ.
  Definition c : Type := Prop.
  Module X (U : E). End X.
End SeedZ.
Module Z : AT := SeedZ.
Module Type QT. Module K := Closed. End QT.
Module SeedQ. Module K := Closed. End SeedQ.
Module Q : QT := SeedQ.
Module Type OUT. Parameter a : Type. End OUT.
Module F (U : E) : OUT. Definition a : Type := Z.c. End F.
Module R := F E0.
Definition read_at : Type := R.a.
Definition read_ba : Type := Z.c.
