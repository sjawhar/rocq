(* Rows S52 to S55 of misc/statement_report_functor.sh, library T.Resolve,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   resolve): in the body of the sealed functor F, B.K := F.B and
   B.A := F.B.K.K.A, and the resolver of B.A maps B.A to B.K.K.A; B.K's
   resolver is left as it is, so B.K is no kernel alias of B. That is
   growth's shape, read in the application R := F Z.
   The statements read R.y and R.y_ax, which OUT leaves without a body, so
   the report reads them in R's implementation, F's body, and names what
   they reach once by the declaration each name stands for
   ([Module_reading.resolve_path]). Resolving R.B.A.loop's path follows
   R.B.A to R.B.K.K.A, and each read of R.B.K...K strengthens R.B into that
   path, where A names a path two labels longer than the last. The walk of
   -o reads none of B's aliases and prints its summary. *)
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
