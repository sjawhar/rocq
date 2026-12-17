(* The Axioms summary of a sealed application of a functor that the type of
   a declared module declares (Rd), which the walk of the implementations
   does not find, and of a functor declared with Declare Module (Rg), which
   it finds, both of type FG2, whose q T1 hides. The summary lists Rg.q from
   the result type of the functor the walk finds, and no Rd.q: the type of
   the functor it does not find is read for the application's fields, not
   listed. *)
Module Type T0. Parameter x : nat. End T0.
Module Type FG2 (A : T0). Parameter p : nat. Parameter q : nat. End FG2.
Module Type DT2. Declare Module G : FG2. End DT2.
Declare Module D2 : DT2.
Declare Module Gd : FG2.
Module Type T1. Parameter p : nat. End T1.
Module Md. Definition x := 0. End Md.
Module Rd : T1 := D2.G Md.
Module Rg : T1 := Gd Md.
Definition fd := Rd.p.
Definition fg := Rg.p.
