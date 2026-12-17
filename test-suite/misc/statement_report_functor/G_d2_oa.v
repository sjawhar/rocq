(* Row G4 of misc/statement_report_functor.sh, a case of the seeded slice of
   BET-1404's cross generator (gen_copy.py CROSS_BELOW=2 CROSS_LINK=b
   CROSS_SEAL=declared CROSS_SEAT=sub, maker oa, variant rw; slice.py --seed
   1404): Print Assumptions names R2.c, which the report must name too. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type CT. Parameter c : nat. End CT.
Module Type FK2 (X : FT). Parameter c : nat. End FK2.
Module Type FK1 (X : FT). Declare Module K2 : FK2. End FK1.
Module Type SB. Declare Module K1 : FK1. End SB.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : SB. End USUB.
Module Fk2 (X : FT) : CT. Definition c := 1. End Fk2.
Module Type LK1. Module K2 := Fk2. End LK1.
Module Fk1 (X : FT) : LK1. Module K2 := Fk2. End Fk1.
Module Type GT (X : FT). Module K1 := Fk1. End GT.
Module Type USUBT. Declare Module FF : GT. End USUBT.
Declare Module DF (Y : FT) : USUB.
Module Type UT. Declare Module Sub : USUBT. End UT.
Module O : UT.
  Module Sub := DF Z.
End O.
Module Oa := O.
Module N := Oa.Sub.
Module A0 := N.FF Z.
Module R1 := A0.K1 Z.
Module R2 := R1.K2 Z.
Definition f : nat := R2.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
