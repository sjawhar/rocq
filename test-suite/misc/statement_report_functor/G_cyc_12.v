(* Row G66 of misc/statement_report_functor.sh, forged with memo-le-cycle:
   D1.P := D2.Q and D2.Q := D1.P, where P's declared type KT1 leaves c
   without a body and Q's, KT2, defines it. The statements read the cycle
   through R1 := Id D1.P and R2 := Id D2.Q, directly, in a functor body
   applied elsewhere, and through S3 : KT1 := Id D1.P in a declared
   module's type; each statement's lines must not depend on the other
   statements requested. *)
Inductive unit : Set := tt.
Module Type ELT. End ELT.
Module B. End B.
Module Type KT1. Parameter c : unit. End KT1.
Module Type KT2. Definition c : unit := tt. End KT2.
Module SeedP. Definition c : unit := tt. End SeedP.
Module Type DT1. Module P : KT1 := SeedP. End DT1.
Declare Module D1 : DT1.
Module SeedQ. Definition c : unit := tt. End SeedQ.
Module Type DT2. Module Q : KT2 := SeedQ. End DT2.
Declare Module D2 : DT2.
Module Id (X : KT1) := X.
Module R1 := Id D1.P.
Module R2 := Id D2.Q.
Module Type DT3. Module S3 : KT1 := Id D1.P. End DT3.
Declare Module D3 : DT3.
Module Wr (X : ELT). Definition k : unit := D1.P.c. End Wr.
Module W := Wr B.
Definition read_a : unit := R1.c.
Definition read_b : unit := R2.c.
Definition read_d : unit := D1.P.c.
Definition read_e : unit := D2.Q.c.
Definition read_w : unit := W.k.
Definition read_t : unit := D3.S3.c.
