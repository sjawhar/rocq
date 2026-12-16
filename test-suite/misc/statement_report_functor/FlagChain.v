(* Rows F759 to F762 of misc/statement_report_functor.sh: the declared
   modules D1 to D4 of the sealed O have UD0 with Module Sub := <alias>, and
   each statement reads O.D<n>.Sub.c, whose kernel constant is the c at the
   end of the alias chain. Q0 := Hq B is an application, so the base's
   reading of s1 (Sub := Q0), s2 (Sub := Q, Q := Q0) and s3 (Sub := Q2,
   Q2 := Q1, Q1 := Q0) reads an object of a module the environment holds as
   an application, whatever chain names it, and their r-same flag is set
   (F759 to F761). s4 reads the same chain of three ending at the structure
   P0, which no application holds, and its flag is clear (F762). Each
   names ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Hq (X : ELT). Definition c := ax. End Hq.
Module Q0 := Hq B.
Module Q := Q0.
Module Q1 := Q0.
Module Q2 := Q1.
Module P0. Definition c := ax. End P0.
Module P1 := P0.
Module P2 := P1.
Module Type UD0. Declare Module Sub : MT. End UD0.
Module Type UD1 := UD0 with Module Sub := Q0.
Module Type UD2 := UD0 with Module Sub := Q.
Module Type UD3 := UD0 with Module Sub := Q2.
Module Type UD4 := UD0 with Module Sub := P2.
Module Type OT.
  Declare Module D1 : UD1. Declare Module D2 : UD2. Declare Module D3 : UD3. Declare Module D4 : UD4.
End OT.
Module O : OT.
  Declare Module D1 : UD1. Declare Module D2 : UD2. Declare Module D3 : UD3. Declare Module D4 : UD4.
End O.
Definition s1 : nat := O.D1.Sub.c.
Definition s2 : nat := O.D2.Sub.c.
Definition s3 : nat := O.D3.Sub.c.
Definition s4 : nat := O.D4.Sub.c.
Print Assumptions s1.
Print Assumptions s2.
Print Assumptions s3.
Print Assumptions s4.
