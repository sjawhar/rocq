(* Row G5 of misc/statement_report_functor.sh, a case of the seeded slice of
   BET-1404's cross generator (gen_copy.py CROSS_BELOW=3 CROSS_LINK=n
   CROSS_SEAL=alias CROSS_SEAT=sub, maker ps, variant cl; slice.py --seed
   1404): Print Assumptions names R3.c, which the report must name too. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type CT. Parameter c : nat. End CT.
Module Type FK3 (X : FT). Parameter c : nat. End FK3.
Module Type FK2 (X : FT). Declare Module K3 : FK3. End FK2.
Module Type FK1 (X : FT). Declare Module K2 : FK2. End FK1.
Module Type SB. Declare Module K1 : FK1. End SB.
Module Z : FT. Definition p := 0. End Z.
Module Fk3 (X : FT) : CT. Definition c := 0. End Fk3.
Module Fk2 (X : FT). Module K3 := Fk3. End Fk2.
Module Fk1 (X : FT). Module K2 := Fk2. End Fk1.
Module X0 (X : FT). Module K1 := Fk1. End X0.
Declare Module DFP (Y : FT) (X : FT) : SB.
Module Type PT. Module FF := X0. End PT.
Module O : PT.
  Module FF := DFP Z.
End O.
Module A0 := O.FF Z.
Module R1 := A0.K1 Z.
Module R2 := R1.K2 Z.
Module R3 := R2.K3 Z.
Definition f : nat := R3.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
