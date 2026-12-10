(* Rows F138 (fu) and F142 (ff) of misc/statement_report_functor.sh, in the
   library T.PFull: a functor that the type of a declared module defines,
   Module G (X : T0). ... End G. in DTf, whose type is its body: p is its
   parameter hax. An application of it is read in that type, bound to the
   argument, as Print Assumptions reads it: the report names
   T.PFull.Ru.hax for the unsealed Ru := Df.G Mf (F138) and T.PFull.Rf.hax
   for the sealed Rf : T1 := Df.G Mf (F142), and not the sealed parameter
   T.PFull.Rf.p. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Type DTf. Module G (X : T0). Parameter hax : nat. Definition p := hax. End G. End DTf.
Declare Module Df : DTf.
Module Mf. Definition x := 0. End Mf.
Module Rf : T1 := Df.G Mf.
Definition ff := Rf.p.
Print Assumptions ff.
Module Ru := Df.G Mf.
Definition fu := Ru.p.
Print Assumptions fu.
