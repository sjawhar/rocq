(* Row F136 (s) of misc/statement_report_functor.sh, in the library T.Once:
   F116's shape (S4_17535850.v) with the target named so that it sorts
   after the identity application that reaches it: Am is a sealed identity
   application of Zm, whose Sub3 is an identity application of M1 := Gd1 M0,
   with M0 declared. The type of p1 reaches Sub0.x0 under Am's names,
   through the strengthening of the identity application, and under Zm's,
   through the declaration its body leads to. The report names each
   declaration once, under the target's name, its canonical name:
   T.Once.Zm.M0.Sub0.x0, although T.Once.Am.M0.Sub0.x0 comes first by name,
   and T.Once.Zm.M1.p1, where Print Assumptions names them under the
   identity applications, as on F37. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Type FG1 (A1 : MTS0). Parameter p1 : (fun _ : nat => nat) A1.Sub0.x0. End FG1.
Declare Module Gd1 : FG1.
Module Type MT1. Parameter p1 : nat. End MT1.
Module Id2 (X2 : MT1) := X2.
Module Type MT3. Declare Module Sub3 : MT1. End MT3.
Module Id4 (X4 : MT3) := X4.
Module Zm.
  Declare Module M0 : MTS0.
  Module M1 := Gd1 M0.
  Module Sub3 : MT1 := Id2 M1.
End Zm.
Module Am : MT3 := Id4 Zm.
Definition s := Am.Sub3.p1.
Print Assumptions s.
