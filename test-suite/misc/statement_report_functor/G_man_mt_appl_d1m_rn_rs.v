(* Row G22 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=mt, case rn-appl-d1m.op;
   slice_man.py --seed 1404): typed module manifest Sub : MT := T, target
   appl, depth d1m, route rn, variant op; the base's reading tries Q's
   application and gives up, naming D.Sub.N.c alone: a try counts
   (architect, 0283f7da), so r-same does not bind, and the report names
   the parameter beside ax, as Print Assumptions names ax. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Hq (X : ELT). Module N. Lemma c : nat. Proof. exact ax. Qed. End N. End Hq.
Module Q := Hq B.
Module Type UD. Module Sub : MT := Q. End UD.
Declare Module D : UD.
Definition f : nat := D.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
