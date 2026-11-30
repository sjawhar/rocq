(* Rows F89 (f89) to F92 (f92) of misc/statement_report_functor.sh, in
   the library T.DeclMod: a field of a sealed application of a functor
   declared with no body, read where the walk of the implementations does
   not find that functor, as F86 to F88 (DeclApp.v) read it where the walk
   finds it. FG1's p has a type that rests on A.x; T1 declares p with type
   nat. F89: Rd : T1 := D.G Md, where G is declared in the type DT of the
   declared module D, and Md.x rests on the axiom ax: the report names the
   parameter T.DeclMod.Rd.p, which has no body, and T.DeclMod.Md.ax, which
   its type as G's type gives it rests on, as Print Assumptions does. F90:
   the same application written in the body of the sealed functor H, as
   X.G Mh with X H's parameter, which Rh := H D0 binds to the declared D0:
   T.DeclMod.Rh.p and T.DeclMod.Mh.ax. F91: the unsealed Ru := D.G Md,
   whose p the environment already gives the type that rests on Md.x:
   T.DeclMod.Ru.p and T.DeclMod.Md.ax. F92: Rm : T1 := Gm Mm, where the
   type FGm of the declared Gm defines p as A.x: p is read through that
   definition, so the report names T.DeclMod.Mm.ax and not Rm.p, as Print
   Assumptions does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Module Type DT. Declare Module G : FG1. End DT.
Declare Module D : DT.
Module Type T1. Parameter p : nat. End T1.

Module Md. Axiom ax : nat. Definition x := ax + 0. End Md.
Module Rd : T1 := D.G Md.
Definition f89 := Rd.p.
Print Assumptions f89.

Declare Module D0 : DT.
Module Mh. Axiom ax : nat. Definition x := ax + 0. End Mh.
Module H (X : DT) : T1 := X.G Mh.
Module Rh := H D0.
Definition f90 := Rh.p.
Print Assumptions f90.

Module Ru := D.G Md.
Definition f91 := Ru.p.
Print Assumptions f91.

Module Type FGm (A : T0). Definition p : nat := A.x. End FGm.
Declare Module Gm : FGm.
Module Mm. Axiom ax : nat. Definition x := ax + 0. End Mm.
Module Rm : T1 := Gm Mm.
Definition f92 := Rm.p.
Print Assumptions f92.
