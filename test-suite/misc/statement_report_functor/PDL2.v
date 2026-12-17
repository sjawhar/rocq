(* Row F145 (f2) of misc/statement_report_functor.sh, in the library
   T.PDL2: DeclLev.v's F124 with the functor two levels below the declared
   module, in modules its type defines, D.E.E2.G. The report names
   T.PDL2.S.Rd.p and T.PDL2.Md.ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Module Type T1. Parameter p : nat. End T1.
Module Type TS. Parameter q : nat. End TS.
Module Md. Axiom ax : nat. Definition x := ax + 0. End Md.
Module Type DT2. Module E. Module E2. Declare Module G : FG1. End E2. End E. End DT2.
Module S : TS.
  Declare Module D : DT2.
  Module Rd : T1 := D.E.E2.G Md.
  Definition q := Rd.p.
End S.
Definition f2 := S.q.
Print Assumptions f2.
