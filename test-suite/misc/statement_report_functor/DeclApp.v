(* Rows F86 (f86) to F88 (f88) of misc/statement_report_functor.sh, in
   the library T.DeclApp: a sealed application R : T1 := Gd1 M of the
   functor Gd1, declared with Declare Module, so with no body. Gd1's type
   declares p, whose type rests on M.x; T1 declares p with type nat. The
   report names the parameter R.p, which has no body, and the axiom that
   its type as the implementation gives it, Gd1's substituted, rests on,
   as Print Assumptions does (F17 is the unsealed application). F86: M.x
   rests on the axiom ax: T.DeclApp.Ra.p and T.DeclApp.Ma.ax. F87: M.x
   reads M's module Hid, whose h rests on ax: T.DeclApp.Rh.p and
   T.DeclApp.Mh.Hid.ax. F88: M.x matches on an inductive of Hid whose
   constructor's argument rests on ax: T.DeclApp.Ri.p and
   T.DeclApp.Mi.Hid.ax. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Declare Module Gd1 : FG1.
Module Type T1. Parameter p : nat. End T1.

Module Ma. Axiom ax : nat. Definition x := ax + 0. End Ma.
Module Ra : T1 := Gd1 Ma.
Definition f86 := Ra.p.
Print Assumptions f86.

Module Mh.
  Module Hid. Axiom ax : nat. Definition h := ax + 0. End Hid.
  Definition x := Hid.h.
End Mh.
Module Rh : T1 := Gd1 Mh.
Definition f87 := Rh.p.
Print Assumptions f87.

Module Mi.
  Module Hid. Axiom ax : nat. Inductive I : Set := c : (fun _ : nat => nat) ax -> I. End Hid.
  Definition x := match Hid.c 0 with Hid.c _ => 0 end.
End Mi.
Module Ri : T1 := Gd1 Mi.
Definition f88 := Ri.p.
Print Assumptions f88.
