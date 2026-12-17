(* Row G43 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (form mx-it-d, case rn-man-d1p.ax): D's own type writes the
   typed identity application Sub : MT := Id D2.K, and D2's type the typed
   manifest K : MT := Y, neither checked by the kernel; target man, depth
   d1p, read through the declared D itself, variant c := ax. The report
   names the declared parameter D.Sub.N.c beside the reach (rule 4) and
   every name Print Assumptions gives. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Id (X : MT) := X.
Module Y. Module Gn (W : ELT). Definition c := ax. End Gn. Module N := Gn B. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Declare Module D : UD.
Definition f : nat := D.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
