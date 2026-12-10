(* Row F143 (fr) of misc/statement_report_functor.sh, in the library
   T.PFr: PFull.v's functor in the type of a module D declared in the body
   of the functor Fo, applied as Rr : T1 := D.G Y in that body, and read
   through Ro := Fo Mr. G's type is read in D's context, the body of Fo
   bound to Mr, so the report names T.PFr.Ro.Rr.hax, as Print Assumptions
   does. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Type DTr. Module G (X : T0). Parameter hax : nat. Definition p := hax. End G. End DTr.
Module Fo (Y : T0).
  Declare Module D : DTr.
  Module Rr : T1 := D.G Y.
  Definition q := Rr.p.
End Fo.
Module Mr. Definition x := 0. End Mr.
Module Ro := Fo Mr.
Definition fr := Ro.q.
Print Assumptions fr.
