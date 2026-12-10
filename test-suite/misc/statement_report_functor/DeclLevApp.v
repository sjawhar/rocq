(* Row F137 (f137) of misc/statement_report_functor.sh, in the library
   T.DeclLevApp: DeclLev.v's F124 with the functor below a module that the
   declared module's type defines by an application, Module E := Mk Md,
   whose functor Mk declares G in its body: Rd : T1 := D.E.G Md inside the
   sealed S, whose type hides D. E is read as an application of Mk, so G is
   Mk's G, and the report names the parameter T.DeclLevApp.S.Rd.p and
   T.DeclLevApp.Md.ax, which its type as G's type gives it rests on, as
   Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Module Type T1. Parameter p : nat. End T1.
Module Type TS. Parameter q : nat. End TS.
Module Md. Axiom ax : nat. Definition x := ax + 0. End Md.
Module Mk (X : T0). Declare Module G : FG1. End Mk.
Module Type DT. Module E := Mk Md. End DT.
Module S : TS. Declare Module D : DT. Module Rd : T1 := D.E.G Md. Definition q := Rd.p. End S.
Definition f137 := S.q.
Print Assumptions f137.
