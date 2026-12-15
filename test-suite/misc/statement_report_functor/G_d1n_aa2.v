(* Row G3 of misc/statement_report_functor.sh, a case of the seeded slice of
   BET-1404's cross generator (gen_copy.py CROSS_BELOW=1 CROSS_LINK=n
   CROSS_SEAL=alias CROSS_SEAT=owner, maker aa2, variant rw; slice.py --seed
   1404): Print Assumptions names R1.c, which the report must name too. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type CT. Parameter c : nat. End CT.
Module Type FK1 (X : FT). Parameter c : nat. End FK1.
Module Type SB. Declare Module K1 : FK1. End SB.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : SB. End USUB.
Module Fk1 (X : FT) : CT. Definition c := 1. End Fk1.
Module X0 (X : FT). Module K1 := Fk1. End X0.
Module Type USUBT. Module FF := X0. End USUBT.
Module Type UTD. Declare Module Sub : USUB. End UTD.
Declare Module DF (Y : FT) : UTD.
Module Type UT. Declare Module Sub : USUBT. End UT.
Module O : UT := DF Z.
Module Oa := O.
Module Ob := Oa.
Module N := Ob.Sub.
Module A0 := N.FF Z.
Module R1 := A0.K1 Z.
Definition f : nat := R1.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
