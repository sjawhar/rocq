(* Rows F75 (f75) to F78 (f78) of misc/statement_report_functor.sh, in
   the library T.HidInd: as in Sib.v, the field x of the submodule Sub of a
   sealed identity application of an application, EB : HT := Id B, where
   Sub.x reads a sibling of Sub in the functor's body that HT hides, here
   an inductive block Hid.I. F75: a sealed Sub, closed, as Print
   Assumptions says. F76: an unsealed Sub, closed. F77: the constructor's
   argument rests on the axiom ax: T.HidInd.EBa.Hid.ax. F78: the block's
   positivity check is bypassed: the flag assumed-positive on
   T.HidInd.EBp.Hid.I. The report names what Print Assumptions names. *)
Set Printing Fully Qualified.
Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Id (X : HT) := X.

Module Gi (Y : HT) : HT.
  Module Hid. Inductive I : Set := c. End Hid.
  Module Sub : SubT. Definition x := match Hid.c with Hid.c => 0 end. End Sub.
End Gi.
Module Bi := Gi Z0.
Module EBi : HT := Id Bi.
Definition f75 := EBi.Sub.x.
Print Assumptions f75.

Module Gu (Y : HT) : HT.
  Module Hid. Inductive I : Set := c. End Hid.
  Module Sub. Definition x := match Hid.c with Hid.c => 0 end. End Sub.
End Gu.
Module Bu := Gu Z0.
Module EBu : HT := Id Bu.
Definition f76 := EBu.Sub.x.
Print Assumptions f76.

Module Ga (Y : HT) : HT.
  Module Hid. Axiom ax : nat. Inductive I : Set := c : (fun _ : nat => nat) ax -> I. End Hid.
  Module Sub : SubT. Definition x := match Hid.c 0 with Hid.c _ => 0 end. End Sub.
End Ga.
Module Ba := Ga Z0.
Module EBa : HT := Id Ba.
Definition f77 := EBa.Sub.x.
Print Assumptions f77.

Module Gp (Y : HT) : HT.
  Module Hid. #[bypass_check(positivity)] Inductive I : Set := c : (I -> nat) -> I. End Hid.
  Module Sub : SubT. Definition x := match Hid.c (fun _ => 0) with Hid.c _ => 0 end. End Sub.
End Gp.
Module Bp := Gp Z0.
Module EBp : HT := Id Bp.
Definition f78 := EBp.Sub.x.
Print Assumptions f78.
