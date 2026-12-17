(* Row G43 of misc/statement_report_functor.sh: the type UD of the
   declared D writes the typed identity application Sub : MT := Id D2.K,
   and the declared D2's type writes the typed manifest K : MT := Y, whose
   N := Gn B is an application with c := ax; the kernel checks neither
   manifest. f reads D.Sub.N.c, with no application on the path. Print
   Assumptions names ax. Neither manifest binds an implementation, so the
   report names D.Sub.N.c, the parameter MT declares (rule 4), beside ax,
   what Gn's body reaches. *)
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
