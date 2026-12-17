(* Row F146 (fm) of misc/statement_report_functor.sh, in the library
   T.PDLm: DeclLev.v's F125, the alias level E := Y in the type of a module
   D declared in the body of the sealed functor Fo, where Y is Fo's own
   parameter, bound to X by Ro := Fo X. The alias's target is read under
   that binding, X, whose type declares G, and the report names
   T.PDLm.Ro.Rd.p and T.PDLm.Md.ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Module Type T1. Parameter p : nat. End T1.
Module Type TS. Parameter q : nat. End TS.
Module Md. Axiom ax : nat. Definition x := ax + 0. End Md.
Module Type DX. Declare Module G : FG1. End DX.
Declare Module X : DX.
Module Fo (Y : DX) : TS.
  Module Type DTy. Module E := Y. End DTy.
  Declare Module D : DTy.
  Module Rd : T1 := D.E.G Md.
  Definition q := Rd.p.
End Fo.
Module Ro := Fo X.
Definition fm := Ro.q.
Print Assumptions fm.
