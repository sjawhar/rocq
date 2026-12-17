(* Row G9 of misc/statement_report_functor.sh, a case of BET-1404's cross
   generator (gen_copy.py CROSS_APP=sealed CROSS_SEAL=alias
   CROSS_SEAT=owner, maker op, variant ax): the copy N.FF is reached through
   HS's parameter S, typed by the sealing text UT, applied to O : UT := DF Z,
   whose implementation UT hides. Print Assumptions names A0.q, which the
   report must name too; a reading that takes the entries below the link
   N := HS O to O.Sub for an implementation names the axiom a alone. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Axiom a : nat.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module X0 (X : FT). Lemma q : nat. Proof. exact a. Qed. End X0.
Module Type USUBT. Module FF := X0. End USUBT.
Module Type UTD. Declare Module Sub : USUB. End UTD.
Declare Module DF (Y : FT) : UTD.
Module Type UT. Declare Module Sub : USUBT. End UT.
Module O : UT := DF Z.
Module HS (S : UT) := S.Sub.
Module N := HS O.
Module A0 : ST := N.FF Z.
Definition f : nat := A0.q.
Print Assumptions f.
