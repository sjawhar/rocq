(* Rows S10 (s10) and S11 (s11) of misc/statement_report_functor.sh, in the
   library T.Cyc, compiled with -noinit, which forge.ml of this directory
   turns, one shape to a copy, into a library coqc refuses to write:
     self-identity    R := Id R
     identity-cycle   Ping := Id Pong, with Pong := Id Ping
   An identity application then reaches the module it implements, and the
   report must still end, naming the sealed parameter. *)
Inductive unit : Set := tt.
Module Type FT. Parameter p : unit. End FT.
Module Z : FT. Definition p := tt. End Z.
Module Id (X : FT) := X.

(* self-identity: forge.ml makes R := Id R. *)
Module R : FT := Id Z.
Definition s10 := R.p.

(* identity-cycle: forge.ml makes Ping := Id Pong. *)
Module Ping : FT := Id Z.
Module Pong : FT := Id Ping.
Definition s11 := Ping.p.
