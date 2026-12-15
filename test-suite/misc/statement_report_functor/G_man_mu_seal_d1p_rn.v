(* Row G35 of misc/statement_report_functor.sh, a case of BET-1404's
   manifest axis (gen_copy.py CROSS_MAN=mu, case rn-seal-d1p.ax; the
   extension's class 5): untyped module alias Sub := Y.Sb, target seal,
   depth d1p, route rn, variant ax. The base's reading tries the sealed
   Y.Sb's hidden N := Gn B, gives up and names the sealed parameter
   Y.Sb.N.c: a try counts (architect, 0283f7da), so r-same does not bind,
   and the report names ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Y. Module Sb : MT. Module Gn (W : ELT). Definition c := ax. End Gn. Module N := Gn B. End Sb. End Y.
Module Type UD. Module Sub := Y.Sb. End UD.
Declare Module D : UD.
Definition f : nat := D.Sub.N.c.
Theorem thm : exists n : nat, n = n. Proof. exists f. reflexivity. Qed.
Print Assumptions f.
