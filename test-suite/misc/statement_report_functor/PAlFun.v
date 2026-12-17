(* Rows F119 (fa2), F120 (fs) and F140 (fa2, walk line) of
   misc/statement_report_functor.sh, in the library T.PAlFun (the same
   shape as output-coqchk/PAlFun.v): a sealed application of the functor G
   that the type of a declared module defines as an alias of a functor with
   a body, whose p is its axiom hax: Ra : T1 := Da.G Ma2, G := Fh in DTa,
   Fh unsealed (F119, F140), and Rs : T1 := Ds.G Ma2, G := Fs in DTs, Fs
   sealed by T1, which leaves p without a body in Fs's type (F120). The walk
   of the implementations does not find G, and reads the application through
   the alias G's type gives, in the body of the functor it names, as Print
   Assumptions does: the report names T.PAlFun.Ra.hax and T.PAlFun.Rs.hax,
   and not the sealed parameters T.PAlFun.Ra.p and T.PAlFun.Rs.p. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Fh (X : T0). Axiom hax : nat. Definition p := hax. End Fh.
Module Type DTa. Module G := Fh. End DTa.
Declare Module Da : DTa.
Module Ma2. Definition x := 0. End Ma2.
Module Ra : T1 := Da.G Ma2.
Definition fa2 := Ra.p.
Print Assumptions fa2.
Module Fs (X : T0) : T1. Axiom hax : nat. Definition p := hax. End Fs.
Module Type DTs. Module G := Fs. End DTs.
Declare Module Ds : DTs.
Module Rs : T1 := Ds.G Ma2.
Definition fs := Rs.p.
Print Assumptions fs.
