(* Row G52 of misc/statement_report_functor.sh: the type UD writes the
   typed identity application Sub : MT := Id D2.K, and the declared D2's
   type writes the typed manifest K : MT := Y, Y.N.M.c := ax; the kernel
   checks neither. f reads R.D.Sub.N.M.c, R := F A, where the body of the
   functor F, sealed by FT, declares D : UD. Print Assumptions names ax.
   Neither manifest binds an implementation, so the report names
   R.D.Sub.N.M.c, the parameter MT declares (rule 4), beside ax. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module M : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Module M. Definition c := ax. End M. End N. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Module Type FT. Declare Module D : UD. End FT.
Module F (X : ELT) : FT. Declare Module D : UD. End F.
Module R := F A.
Definition f : nat := R.D.Sub.N.M.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
