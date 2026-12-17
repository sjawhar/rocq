(* Row G46 of misc/statement_report_functor.sh: the type UD writes the
   typed identity application Sub : MT := Id D2.K, and the declared D2's
   type writes the typed manifest K : MT := Y, Y.N.c := ax; the kernel
   checks neither. f reads O.D.Sub.N.c, where the sealed O : OT declares
   D : UD in its implementation. Print Assumptions names ax. Neither
   manifest binds an implementation, so the report names O.D.Sub.N.c,
   the parameter MT declares (rule 4), beside ax. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Definition c := ax. End N. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module O : OT. Declare Module D : UD. End O.
Definition f : nat := O.D.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
