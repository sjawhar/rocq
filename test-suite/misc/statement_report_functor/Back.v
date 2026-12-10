(* Rows S57 to S61 of misc/statement_report_functor.sh, library T.Back,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   back, Outer.v's forge): in the body of the functor F, the aliases X and A
   of Placeholder become X := B and A := F.X.R.C. In the application
   B.R := F Z, the alias B.R.A then leads to B.R.X.R.C, C := Id A reaches
   B.R.X.R.A, and so on: each module path is two labels longer than the one
   before, and the walk reads B.R.X.R as the module B.R again, which the
   reading refuses, since a path holds no module twice.
   s_ax and s_flag read B.R.A's objects, s_y those of Y : AT := B.R.A. The
   report names the sealed parameter where it cannot read B.R.A's
   implementation: B.R.A.ax for s_ax, and Placeholder.ax, the axiom of the
   implementation it reads of the compiled F, beside it; Placeholder.ax and
   Y.ax for s_y; s_flag's fixpoint is named with its flag. s_ok is closed;
   s_ax2 := s_ax reads s_ax's closure again. The walk of -o follows the
   chain to its step bound. *)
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

Module Id (Y : AT) : AT := Y.

Module F (U : S0).
  Module X : AT := Placeholder.
  Module A : AT := Placeholder.
  Module C : AT := Id A.
  Definition y_flag : unit := A.loop tt.
  Definition y_ax : unit := A.ax.
  Definition y_c : unit := C.loop tt.
End F.

Module B.
  Module R := F Z.
End B.

Module Y : AT := B.R.A.

Definition s_ax : unit := B.R.A.ax.
Definition s_flag : unit := B.R.A.loop tt.
Definition s_y : unit := Y.ax.
Definition s_ok : unit := tt.
Definition s_ax2 : unit := s_ax.
