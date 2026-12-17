(* Rows V38 and V40 of misc/statement_report_functor.sh: MemoCycT.v with
   the two declared types swapped, P : KT2 and Q : KT1. *)
Inductive unit : Set := tt.
Module Type KT1. Parameter c : unit. End KT1.
Module Type KT2. Definition c : unit := tt. End KT2.
Module SeedP. Definition c : unit := tt. End SeedP.
Module Type DT1. Module P : KT2 := SeedP. End DT1.
Declare Module D1 : DT1.
Module SeedQ. Definition c : unit := tt. End SeedQ.
Module Type DT2. Module Q : KT1 := SeedQ. End DT2.
Declare Module D2 : DT2.
Module Id (X : KT1) := X.
Module R1 := Id D1.P.
Module R2 := Id D2.Q.
Definition read_at : unit := R1.c.
Definition read_ba : unit := R2.c.
Definition read_d : unit := D1.P.c.
Definition read_e : unit := D2.Q.c.
