(* Row V16 of misc/statement_report_functor.sh: two declaration views of one
   path, B.N, which Field_owner reads one after the other. B : S := F Z is
   sealed by S, whose N : SN declares loop without a body; F's body writes
   N : SNB := A.N, where SNB gives loop a flagged body of its own. The
   reading of B.N.loop reads B's type first, where N is S's N (loop
   without a body, so the reading goes on), then B.N itself, whose own type
   SNB gives loop a body: B.N.loop is SNB's own declaration, apart from
   A.N.loop. Field_owner's index is kept at the path B.N for the body it
   was built from: the second view is another body and is indexed again.
   s reads both loops, t reads B.N.loop and u reads A.N.loop. Each is tested
   alone, s and t in both orders and repeated, and u also in mixed requests.
   At -j 1 and -j 2, with the flag and without, each gives the same lines. *)
Set Printing Fully Qualified.
Module Type S0. End S0.
Module Z. End Z.
Module A.
  Module N.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End N.
End A.
Module Type SN. Parameter loop : nat -> nat. End SN.
Module Type SNB. #[bypass_check(guard)] Definition loop := A.N.loop. End SNB.
Module Type S. Declare Module N : SN. End S.
Module F (X : S0).
  Module N : SNB := A.N.
End F.
Module B : S := F Z.
Definition s : nat := A.N.loop 0 + B.N.loop 0.
Definition t : nat := B.N.loop 0.
Definition u : nat := A.N.loop 0.
Print Assumptions s.
Print Assumptions t.
Print Assumptions u.
