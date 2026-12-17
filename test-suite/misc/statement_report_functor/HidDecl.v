(* Rows F113 (f113) and F114 (f114) of misc/statement_report_functor.sh, in
   the library T.HidDecl: a sealed application Rd : T1 := D.G Md of the
   functor G that the type DT of the declared module D declares, where a
   sealing type hides D, so that the environment holds no module at D.G:
   D is declared in the sealed S : TS (F113), or in the body of the functor
   F sealed by TS, which R := F Md applies (F114). The report names the
   parameter, T.HidDecl.S.Rd.p and T.HidDecl.R.Rd.p, and T.HidDecl.Md.ax,
   which its type as G's type gives it rests on, as Print Assumptions
   does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Module Type DT. Declare Module G : FG1. End DT.
Module Type T1. Parameter p : nat. End T1.
Module Type TS. Parameter q : nat. End TS.
Module Md. Axiom ax : nat. Definition x := ax + 0. End Md.

Module S : TS.
  Declare Module D : DT.
  Module Rd : T1 := D.G Md.
  Definition q := Rd.p.
End S.
Definition f113 := S.q.
Print Assumptions f113.

Module F (Y : T0) : TS.
  Declare Module D : DT.
  Module Rd : T1 := D.G Md.
  Definition q := Rd.p.
End F.
Module R := F Md.
Definition f114 := R.q.
Print Assumptions f114.
