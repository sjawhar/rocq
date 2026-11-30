(* Rows F188 (f188), F189 (f189) and F190 (f190) of
   misc/statement_report_functor.sh, in the library T.IndK: y matches on the
   constructor c of a block whose type rests on ax, c : (fun _ => nat) ax -> t,
   while the type of the module that holds y gives that block as KT2, whose c
   has the type nat -> t. y was typed against the block that rests on ax, so
   the report names T.IndK.ax on all three, by the rule of
   dispatch://BET-1404/comment/41166c5d-a03a-4e91-a972-d16601cc18a4, where
   Print Assumptions is closed
   (pinned): K : KT in the body of the sealed functor Outer, read through
   O1 := Outer A (F188); I := Impl A in the plain sealed module Ms, whose
   functor Impl's body declares the block (F189); and K : KT in the plain
   sealed module Mc, with no application, the control (F190). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type KT. Inductive t : Set := c : (fun _ : nat => nat) ax -> t. End KT.
Module Type KT2. Inductive t : Set := c : nat -> t. End KT2.
Module Type TS. Declare Module K : KT2. Parameter y : nat. End TS.

Module Outer (Y : T0) : TS.
  Module K : KT. Inductive t : Set := c : (fun _ : nat => nat) ax -> t. End K.
  Definition y : nat := match K.c 0 with K.c n => n end.
End Outer.
Module O1 := Outer A.
Definition f188 : nat := O1.y.
Print Assumptions f188.

Module Impl (Z : T0). Inductive t : Set := c : (fun _ : nat => nat) ax -> t. End Impl.
Module Type TSI. Declare Module I : KT2. Parameter y : nat. End TSI.
Module Ms : TSI.
  Module I := Impl A.
  Definition y : nat := match I.c 0 with I.c n => n end.
End Ms.
Definition f189 : nat := Ms.y.
Print Assumptions f189.

Module Mc : TS.
  Module K : KT. Inductive t : Set := c : (fun _ : nat => nat) ax -> t. End K.
  Definition y : nat := match K.c 0 with K.c n => n end.
End Mc.
Definition f190 : nat := Mc.y.
Print Assumptions f190.
