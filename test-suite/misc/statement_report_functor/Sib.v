(* Rows F64 (f64) to F67 (f67) of misc/statement_report_functor.sh, in the
   library T.Sib: the field x of the submodule Sub of a sealed identity
   application of an application, EB : HT := Id B, as in Eid.v, where Sub.x
   reads a sibling of Sub in the functor's body that HT hides. F64: a module
   Hid whose h rests on the axiom ax, and a sealed Sub; the report names
   T.Sib.EBh.Hid.ax, as Print Assumptions does. F65: Hid's h rests on a
   fixpoint whose guard check is bypassed; the report names the flag
   unsafe-fixpoint on T.Sib.EBg.Hid.g, as Print Assumptions does. F66: F64
   with an unsealed Sub: T.Sib.EBu.Hid.ax. F67: the sibling is a constant
   h of the body itself, resting on the body's axiom ax: T.Sib.EBc.ax. *)
Set Printing Fully Qualified.
Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Id (X : HT) := X.

Module Gh (Y : HT) : HT.
  Module Hid. Axiom ax : nat. Definition h := ax + 0. End Hid.
  Module Sub : SubT. Definition x := Hid.h. End Sub.
End Gh.
Module Bh := Gh Z0.
Module EBh : HT := Id Bh.
Definition f64 := EBh.Sub.x.
Print Assumptions f64.

Module Gg (Y : HT) : HT.
  Module Hid.
    #[bypass_check(guard)]
    Fixpoint g (n : nat) : nat := match n with 0 => 0 | Datatypes.S m => g (Datatypes.S m) end.
    Definition h := g 0.
  End Hid.
  Module Sub : SubT. Definition x := Hid.h. End Sub.
End Gg.
Module Bg := Gg Z0.
Module EBg : HT := Id Bg.
Definition f65 := EBg.Sub.x.
Print Assumptions f65.

Module Gu (Y : HT) : HT.
  Module Hid. Axiom ax : nat. Definition h := ax + 0. End Hid.
  Module Sub. Definition x := Hid.h. End Sub.
End Gu.
Module Bu := Gu Z0.
Module EBu : HT := Id Bu.
Definition f66 := EBu.Sub.x.
Print Assumptions f66.

Module Gc (Y : HT) : HT.
  Axiom ax : nat. Definition h := ax + 0.
  Module Sub : SubT. Definition x := h. End Sub.
End Gc.
Module Bc := Gc Z0.
Module EBc : HT := Id Bc.
Definition f67 := EBc.Sub.x.
Print Assumptions f67.
