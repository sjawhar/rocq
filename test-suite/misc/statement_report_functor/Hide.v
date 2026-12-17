(* Rows F68 (f68) to F74 (f74) of misc/statement_report_functor.sh, in the
   library T.Hide: the field of the submodule Sub of a sealed identity
   application C of a sealed module M, whose implementation defines Sub by
   an expression naming its sibling M0, which M's type hides (the
   comparison's groups K1 and K2). F68: Sub := M0, M0.x resting on the
   axiom ax; the report names T.Hide.Ca.M0.ax, the object Print
   Assumptions names T.Hide.Ca.Sub.ax, under the module the alias names,
   as on F37. F69: Sub := Id0 M0: T.Hide.Ci.Sub.ax. F70: Sub := F1s M0,
   F1s a sealed functor whose y reads its parameter's x: T.Hide.Cs.M0.ax.
   F71: the same with an unsealed functor F1u: T.Hide.Cu.M0.ax. F72: F68
   with M0.x resting on a fixpoint whose guard check is bypassed: the flag
   unsafe-fixpoint on T.Hide.Cg.M0.g, where Print Assumptions names it on
   T.Hide.Cg.Sub.g, as on F37. F73: F68 with M0.x reading Hid.h, a sibling
   of M0 that M's type hides too, resting on the axiom ax:
   T.Hide.Ce.Hid.ax. F74: the sibling Hid of Sib.v's F64 read straight
   through the application Bh, as Bh.Sub.x: T.Sib.Bh.Hid.ax. Each but F68
   and F72 is named as Print Assumptions names it. *)
Set Printing Fully Qualified.
Require T.Sib.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter y : nat. End T1.
Module Type T2. Declare Module Sub : T0. End T2.
Module Type T2y. Declare Module Sub : T1. End T2y.
Module Id0 (X : T0) := X.
Module Id2 (X : T2) := X.
Module Id2y (X : T2y) := X.
Module F1s (X : T0) : T1. Definition y := X.x. End F1s.
Module F1u (X : T0). Definition y := X.x. End F1u.

Module Ma : T2.
  Module M0. Axiom ax : nat. Definition x := ax + 0. End M0.
  Module Sub := M0.
End Ma.
Module Ca : T2 := Id2 Ma.
Definition f68 := Ca.Sub.x.
Print Assumptions f68.

Module Mi : T2.
  Module M0. Axiom ax : nat. Definition x := ax + 0. End M0.
  Module Sub := Id0 M0.
End Mi.
Module Ci : T2 := Id2 Mi.
Definition f69 := Ci.Sub.x.
Print Assumptions f69.

Module Ms : T2y.
  Module M0. Axiom ax : nat. Definition x := ax + 0. End M0.
  Module Sub := F1s M0.
End Ms.
Module Cs : T2y := Id2y Ms.
Definition f70 := Cs.Sub.y.
Print Assumptions f70.

Module Mu : T2y.
  Module M0. Axiom ax : nat. Definition x := ax + 0. End M0.
  Module Sub := F1u M0.
End Mu.
Module Cu : T2y := Id2y Mu.
Definition f71 := Cu.Sub.y.
Print Assumptions f71.

Module Mg : T2.
  Module M0.
    #[bypass_check(guard)] Fixpoint g (n : nat) : nat := g n.
    Definition x := g 0.
  End M0.
  Module Sub := M0.
End Mg.
Module Cg : T2 := Id2 Mg.
Definition f72 := Cg.Sub.x.
Print Assumptions f72.

Module Me : T2.
  Module Hid. Axiom ax : nat. Definition h := ax + 0. End Hid.
  Module M0. Definition x := Hid.h. End M0.
  Module Sub := M0.
End Me.
Module Ce : T2 := Id2 Me.
Definition f73 := Ce.Sub.x.
Print Assumptions f73.

Definition f74 := T.Sib.Bh.Sub.x.
Print Assumptions f74.
