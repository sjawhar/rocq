(* Rows K5 to K7 of misc/statement_report_functor.sh, compiled with
   -noinit as the libraries T.Decl6 (K5, as written), T.Decl6w (K6) and
   T.Decl6wk (K7), which this directory's forge.ml rewrites (shapes decl6w
   and decl6wk): the alias X := W0 in the type of the declared module D
   becomes X := W, or X := W.K, where W := D.X, so that W and the alias in
   D's type name each other. The statement s2 reads R2.K.c, with R2 sealed
   by WT over the identity application Id W. *)
Inductive unit : Set := tt.
Module W0. Module K. Axiom c : unit. End K. End W0.
Module Type T. Module X := W0. End T.
Declare Module D : T.
Module W := D.X.
Definition st := W.K.c.
Module Type KT. Parameter c : unit. End KT.
Module Type WT. Declare Module K : KT. End WT.
Module Type FT. Parameter p : unit. End FT.
Module F (A : WT) : FT. Definition p := A.K.c. End F.
Module R := F W.
Definition s := R.p.
Module Id (A : WT) := A.
Module R2 : WT := Id W.
Definition s2 := R2.K.c.
