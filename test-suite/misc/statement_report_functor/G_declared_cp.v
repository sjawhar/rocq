(* Row G8 of misc/statement_report_functor.sh, a case of the seeded slice of
   BET-1404's cross generator (gen_copy.py CROSS_APP=sealed
   CROSS_SEAL=declared CROSS_SEAT=owner, maker cp, variant cl; slice.py --seed
   1404): Print Assumptions names A0.q, which the report must name too. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type GT (X : FT). Lemma q : nat. Proof. exact 0. Qed. End GT.
Module Type USUBT. Declare Module FF : GT. End USUBT.
Module Type UTD. Declare Module Sub : USUB. End UTD.
Declare Module DF (Y : FT) : UTD.
Module Type UT. Declare Module Sub : USUBT. End UT.
Module O : UT := DF Z.
Module N := O.Sub.
Module A0 : ST := N.FF Z.
Definition f : nat := A0.q.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
