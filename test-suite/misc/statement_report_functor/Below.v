(* Rows F81 (f81) to F85 (f85) of misc/statement_report_functor.sh, in
   the library T.Below: Hide.v's F68 one submodule deeper. C : T3 := Id3 M
   is a sealed identity application of a sealed module M, whose
   implementation defines Sub3 by an expression naming its sibling M1,
   which T3 hides, and the statement reads C.Sub3.Sub1.x, below the
   expression's target (the comparison's depth-4 family). F81: Sub3 := M1,
   Sub1.x resting on the axiom ax: the report names T.Below.Ca.M1.Sub1.ax,
   the object Print Assumptions names T.Below.Ca.Sub3.Sub1.ax, under the
   module the alias names, as on F37. F82: F81 with Sub1.x resting on a
   fixpoint whose guard check is bypassed: the flag unsafe-fixpoint on
   T.Below.Cg.M1.Sub1.g, where Print Assumptions names it on
   T.Below.Cg.Sub3.Sub1.g. F83: Sub3 := Id1 M1: T.Below.Ci.Sub3.Sub1.ax,
   as Print Assumptions names it. F84: a sealed Sub3 : T1 := M1:
   T.Below.Cs.M1.Sub1.ax, where Print Assumptions names
   T.Below.Cs.Sub3.Sub1.ax. F85: F81 with Sub1.x reading Hid.h, a sibling
   of Sub1 in M1: T.Below.Ce.M1.Hid.ax, where Print Assumptions names
   T.Below.Ce.Sub3.Hid.ax. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Declare Module Sub1 : T0. End T1.
Module Type T3. Declare Module Sub3 : T1. End T3.
Module Id1 (X : T1) := X.
Module Id3 (X : T3) := X.

Module Ma : T3.
  Module M1. Module Sub1. Axiom ax : nat. Definition x := ax + 0. End Sub1. End M1.
  Module Sub3 := M1.
End Ma.
Module Ca : T3 := Id3 Ma.
Definition f81 := Ca.Sub3.Sub1.x.
Print Assumptions f81.

Module Mg : T3.
  Module M1.
    Module Sub1.
      #[bypass_check(guard)] Fixpoint g (n : nat) : nat := g n.
      Definition x := g 0.
    End Sub1.
  End M1.
  Module Sub3 := M1.
End Mg.
Module Cg : T3 := Id3 Mg.
Definition f82 := Cg.Sub3.Sub1.x.
Print Assumptions f82.

Module Mi : T3.
  Module M1. Module Sub1. Axiom ax : nat. Definition x := ax + 0. End Sub1. End M1.
  Module Sub3 := Id1 M1.
End Mi.
Module Ci : T3 := Id3 Mi.
Definition f83 := Ci.Sub3.Sub1.x.
Print Assumptions f83.

Module Ms : T3.
  Module M1. Module Sub1. Axiom ax : nat. Definition x := ax + 0. End Sub1. End M1.
  Module Sub3 : T1 := M1.
End Ms.
Module Cs : T3 := Id3 Ms.
Definition f84 := Cs.Sub3.Sub1.x.
Print Assumptions f84.

Module Me : T3.
  Module M1.
    Module Hid. Axiom ax : nat. Definition h := ax + 0. End Hid.
    Module Sub1. Definition x := Hid.h. End Sub1.
  End M1.
  Module Sub3 := M1.
End Me.
Module Ce : T3 := Id3 Me.
Definition f85 := Ce.Sub3.Sub1.x.
Print Assumptions f85.
