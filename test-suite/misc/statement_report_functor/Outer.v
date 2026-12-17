(* Row S56 of misc/statement_report_functor.sh, library T.Outer, compiled
   with -noinit, before this test's forge.ml rewrites it (shape outer): in
   the body of the functor F, the aliases X and A of Placeholder become
   X := B and A := F.X.R.C. In the application B.R := F Z, C := Id A then
   reaches B.R.A, the alias B.R.A leads to B.R.X.R.C, which reaches
   B.R.X.R.A, and so on: each resolution answers a module two labels
   longer than the one before.
   s := Q.y, where Q := G Z is sealed by GT, which leaves y without a body,
   so the report reads y in G's body: P.d, where P : PT := B.R.C leaves d
   without a body too, so the report reads P's implementation, which
   resolves P to B.R.C. Under -d statement-report-walk, the report then
   resolves each module such an answer leads to
   ([Module_reading.resolve_outermost]), along that chain. d is Prop, so s
   is closed; the reading refuses B.R.X.R, whose prefix B.R holds the same
   module, so -compare fails s with the reason that names that path. The
   walk of -o follows the chain to its step bound. *)
Inductive unit : Set := tt.

Module Type S0. End S0.
Module Z. End Z.

Module Type AT.
  Definition d : Type := Prop.
End AT.

Module Placeholder.
  Definition d : Type := Prop.
End Placeholder.

Module Id (Y : AT) : AT := Y.

Module F (U : S0).
  Module X : AT := Placeholder.
  Module A : AT := Placeholder.
  Module C : AT := Id A.
End F.

Module B.
  Module R := F Z.
End B.

Module Type PT. Parameter d : Type. End PT.
Module P : PT := B.R.C.

Module Type GT. Parameter y : Type. End GT.
Module G (W : S0) : GT.
  Definition y : Type := P.d.
End G.
Module Q : GT := G Z.

Definition s : Type := Q.y.
