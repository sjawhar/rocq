(* Row F194 (s) of misc/statement_report_functor.sh, in the library
   T.IdSeal: in Outer0's body, Q0 := Id1 N0 for the body's own N0, sealed by
   KD0, whose f0 rests on ax; Outer0's type TS0 redeclares N0 and Q0 as KS0,
   whose f0 is fun n => n. x0 was typed against Q0 as N0's own declaration
   in scope gives it, KD0, so the report names T.IdSeal.ax, where Print
   Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type Triv. End Triv.
Module Zt. End Zt.
Module Type KS0. Definition f0 : nat -> nat := fun n => n. End KS0.
Module Type KD0. Definition f0 : nat -> nat := fun n => (fun _ : nat => n) ax. End KD0.
Module Type TS0. Declare Module N0 : KS0. Declare Module Q0 : KS0. Parameter x0 : nat. End TS0.
Module Id1 (X1 : KS0) := X1.
Module Outer0 (Y0 : Triv) : TS0.
  Module N0 : KD0. Definition f0 : nat -> nat := fun n => (fun _ : nat => n) ax. End N0.
  Module Q0 := Id1 N0.
  Definition x0 : nat := Q0.f0 0.
End Outer0.
Module M0 := Outer0 Zt.
Definition s := M0.x0.
Print Assumptions s.
