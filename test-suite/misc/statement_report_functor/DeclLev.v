(* Rows F124 (f124) and F125 (f125) of misc/statement_report_functor.sh, in
   the library T.DeclLev: HidDecl.v's F113, a sealed application of a
   functor that the type of a declared module declares, where a sealing
   type hides that declared module, with the functor one module further
   down in that type: in a module the type defines, Module E. ... End E.
   (F124), and in one it defines as an alias, Module E := X, of a declared
   module X whose type declares the functor (F125). The report names the
   parameter, T.DeclLev.S.Rd.p and T.DeclLev.S2.Rd.p, and T.DeclLev.Md.ax,
   which its type as the functor's type gives it rests on, as Print
   Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Module Type T1. Parameter p : nat. End T1.
Module Type TS. Parameter q : nat. End TS.
Module Md. Axiom ax : nat. Definition x := ax + 0. End Md.

Module Type DT. Module E. Declare Module G : FG1. End E. End DT.
Module S : TS.
  Declare Module D : DT.
  Module Rd : T1 := D.E.G Md.
  Definition q := Rd.p.
End S.
Definition f124 := S.q.
Print Assumptions f124.

Module Type DX. Declare Module G : FG1. End DX.
Declare Module X : DX.
Module Type DTa. Module E := X. End DTa.
Module S2 : TS.
  Declare Module D : DTa.
  Module Rd : T1 := D.E.G Md.
  Definition q := Rd.p.
End S2.
Definition f125 := S2.q.
Print Assumptions f125.
