(* Row G38 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (form man-it, case ra-man-d1m.op): D's own type writes the
   typed identity application Sub : MT := Id D2.K, and D2's type the typed
   manifest K : MT := Y, neither checked by the kernel; target man, depth
   d1m, read through R := DF A, DF declared with no body, variant an opaque
   c whose proof uses ax. The report names the declared parameter R.Sub.N.c
   beside the reach (rule 4) and every name Print Assumptions gives. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Lemma c : nat. Proof. exact ax. Qed. End N. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition f : nat := R.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
