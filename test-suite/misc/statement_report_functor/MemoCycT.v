(* Rows V37 and V39 of misc/statement_report_functor.sh, forged with
   memo-le-cycle: D1.P := D2.Q and D2.Q := D1.P, where P's declared type
   KT1 leaves c without a body and Q's, KT2, defines it. read_at and read_ba
   read the cycle through R1 := Id D1.P and R2 := Id D2.Q, read_d and read_e
   directly. A cut answer for one module of the cycle, kept for the next
   statement, would hold KT2 alone; each statement's lines must equal its
   standalone lines in every order. *)
Inductive unit : Set := tt.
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
Definition read_at : unit := R1.c.
Definition read_ba : unit := R2.c.
Definition read_d : unit := D1.P.c.
Definition read_e : unit := D2.Q.c.
