(* Row G24 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=it, case rn-man-d0.op; slice_man.py
   --seed 1404): typed identity application Sub : MT := Id T, target man,
   depth d0, route rn, variant op; the kernel does not check it; Print
   Assumptions names ax, which the report must name too; the base checker
   names ax alone, but it reads the application Id T, so r-same does not
   keep that, and rule 4 names the declared parameter beside it
   (dispatch://BET-1404/comment/3d50d31a-f63d-41d5-848a-eb20b7d2f6c1). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Y. Lemma c : nat. Proof. exact ax. Qed. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Declare Module D : UD.
Definition f : nat := D.Sub.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
