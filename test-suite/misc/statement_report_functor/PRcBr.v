(* Rows F757 and F758 of misc/statement_report_functor.sh: the declared
   D's own type writes the sealed structure E : ET with c := ax3, a body
   the kernel does not check against any implementation of D. s reads
   D.E.c inside the body of F, through R := F A0, so the base's reading
   tries an application, r-same does not bind, and the report names ET's
   parameter D.E.c beside ax3 (F757, pinned: Print Assumptions names ax3).
   t reads D.E.c directly, with no application, so the report is the
   base's, ax3 (F758). *)
Set Printing Fully Qualified.
Module Type T. End T.
Module A0. End A0.
Axiom ax3 : nat.
Module Type ET. Parameter c : nat. End ET.
Module Type DT.
  Module E : ET. Definition c : nat := ax3. End E.
End DT.
Declare Module D : DT.
Module F (X : T). Definition k : nat := D.E.c. End F.
Module R := F A0.
Definition s := R.k.
Definition t := D.E.c.
Print Assumptions s.
Print Assumptions t.
