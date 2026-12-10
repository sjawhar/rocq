(* Rows S10 (s10), S11 (s11) and S13 (s13) of
   misc/statement_report_functor.sh, in the library T.Cyc, compiled with
   -noinit, which forge.ml of this directory turns, one shape to a copy,
   into a library coqc refuses to write:
     self-identity          R := Id R
     identity-cycle         Ping := Id Pong, with Pong := Id Ping
     declared-alias-cycle   E := D.E in the type of the declared module D
   An identity application, or an alias, then reaches the module it
   implements, and the report must still end, naming the sealed
   parameter. *)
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

(* declared-alias-cycle, row S13: forge.ml makes E := D.E in D's type, an
   alias the walk would follow round for ever, through the levels of a
   declared module's type, to find the functor G that D.E.G names. *)
Module Type T13. Parameter x : unit. End T13.
Module Type FG13 (A : T13). Parameter p : unit. End FG13.
Module Type DX13. Declare Module G : FG13. End DX13.
Declare Module X : DX13.
Module Type DT13. Module E := X. End DT13.
Declare Module D : DT13.
Module Md. Definition x := tt. End Md.
Module Rd : FT := D.E.G Md.
Definition s13 := Rd.p.
