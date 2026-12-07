(* Row V8 of misc/statement_report_functor.sh, compiled with -noinit as
   T.ChainStop and forged by misc/rocqchk-walk-stop/forge.ml with the shape
   alias-two-cycle, which makes Ping := Pong and Pong := Ping. That forge
   finds the library's path in RW's expression F A, so this file declares
   S, A, F and RW as Stops.v does. W2 := W1 := Ping is a chain of aliases
   that leads into the forged cycle, and H2 := H1 := Defines an honest
   chain beside it, whose end the walk keeps. *)
Inductive unit : Set := tt.

Module Type T. Parameter p : unit. End T.
Module Type Empty. End Empty.
Module Type S. End S.

Module Defines. Definition p := tt. End Defines.
Module A. End A.
Module F (X : S). Axiom ax : unit. End F.
Module RW := F A.

(* alias-two-cycle: Ping := Pong and Pong := Ping. *)
Module Ping : T := Defines.
Module Pong : Empty := Defines.

Module W1 : T := Ping.
Module W2 : T := W1.
Module H1 : T := Defines.
Module H2 : T := H1.

Definition s_ping := Ping.p.
Definition s_chain : unit := (fun _ _ : unit => tt) W2.p W1.p.
Definition s_honest : unit := (fun _ _ : unit => tt) H2.p H1.p.
