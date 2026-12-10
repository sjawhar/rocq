(* Rows W2 and W2b of misc/statement_report_functor.sh, library T.W2,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   w2, growth's forge): B.K := B and B.A := B.K.K.A, so that the readings
   of B.A follow links whose paths grow at each link, as in Growth.v. X is
   a sealed alias of B.A, G a functor whose expression is X, and Z a sealed
   application of G: s_x reads B.A through X, and s_z through G, whose
   expression the reading of Z reads before X. Each statement names the
   sealed parameter its reading stops at, B.A.ax, X.ax and Z.ax, whichever
   of the others comes first. *)
Inductive unit : Set := tt.
Module Type AT.
  Parameter ax : unit.
End AT.
Module Placeholder.
  Parameter ax : unit.
End Placeholder.
Module B.
  Module K : AT := Placeholder.
  Module A : AT := Placeholder.
End B.
Module X : AT := B.A.
Module G (Y : AT) := X.
Module Z : AT := G Placeholder.
Definition s_ax : unit := B.A.ax.
Definition s_x : unit := X.ax.
Definition s_z : unit := Z.ax.
