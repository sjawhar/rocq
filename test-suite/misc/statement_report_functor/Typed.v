(* Rows S48 to S51 of misc/statement_report_functor.sh, library T.Typed,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   typed): in the body of the sealed functor F, B.K := F.B and
   B.A := F.B.K.K.A, and the resolvers of B.K and B.A map B.K to B and B.A
   to B.K.K.A. So in the application R := F Z, R.B.K is an alias of R.B,
   and each read of R.B.K...K strengthens R.B into that path, where A names
   a path two labels longer than the last.
   The statements read R.y and R.y_ax, which OUT leaves without a body, so
   the report reads them in R's implementation, F's body, and asks whether
   the term y (and y_ax) was typed inside the module of B.A.loop (B.A.ax).
   That question ([Module_reading.typed_inside]) follows R.B.A's links:
   B.A to B.K.K.A, then, by the strengthened aliases, to paths that grow
   without end. The walk of -o reads none of B's aliases and prints its
   summary. *)
Inductive unit : Set := tt.

Module Type S0. End S0.
Module Z. End Z.

Module Type AT.
  Parameter ax : unit.
  #[bypass_check(guard)] Fixpoint loop (u : unit) : unit := loop u.
End AT.

Module Placeholder.
  Parameter ax : unit.
  #[bypass_check(guard)] Fixpoint loop (u : unit) : unit := loop u.
End Placeholder.

Module Type OUT.
  Parameter y : unit.
  Parameter y_ax : unit.
End OUT.

Module F (X : S0) : OUT.
  Module B.
    Module K : AT := Placeholder.
    Module A : AT := Placeholder.
  End B.
  Definition y : unit := B.A.loop tt.
  Definition y_ax : unit := B.A.ax.
End F.

Module R : OUT := F Z.

Definition s_flag : unit := R.y.
Definition s_ax : unit := R.y_ax.
