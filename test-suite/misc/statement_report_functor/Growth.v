(* Rows S44 to S47 and Q1 of misc/statement_report_functor.sh, library
   T.Growth, compiled with -noinit, before this test's forge.ml rewrites it
   (shape growth): B.K := B, B.A := B.K.K.A, and B.A's resolver maps B.A to
   B.K.K.A. B is a structure. So each read of B.K...K strengthens B into
   that path, and the alias A there names a path two labels longer than
   the last: a chain of links whose paths grow at each link. The walk of
   -o ends at its alias-cycle stop, and the readings of -statement-report
   and -compare that follow those links refuse B.K.K, whose prefix B.K
   holds the same module (s_ax also refuses B.K, whose prefix B does),
   where -d statement-report-walk prints a "same module" line.
   s_flag reaches B.A.loop, which AT gives a body, so it reads no functor
   application and names its flag, as the reading that enters none does.
   s_ax reaches B.A.ax, which AT leaves without a body, so the reading ends
   at the refusal and names that sealed parameter; -compare fails it even
   where that parameter is permitted. s_ok is closed and reads nothing;
   s_ax2 := s_ax reads s_ax's closure again, after s_ax or alone. *)
Inductive unit : Set := tt.

Module Type AT.
  Parameter ax : unit.
  #[bypass_check(guard)] Fixpoint loop (u : unit) : unit := loop u.
End AT.

Module Placeholder.
  Parameter ax : unit.
  #[bypass_check(guard)] Fixpoint loop (u : unit) : unit := loop u.
End Placeholder.

Module B.
  Module K : AT := Placeholder.
  Module A : AT := Placeholder.
End B.

Definition s_flag : unit := B.A.loop tt.
Definition s_ax : unit := B.A.ax.
Definition s_ok : unit := tt.
Definition s_ax2 : unit := s_ax.
