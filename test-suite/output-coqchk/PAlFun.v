(* The Axioms summary of a sealed application of the functor G that the
   type of a declared module defines as an alias of a functor with a body,
   whose p is its axiom hax: Ra : T1 := Da.G Ma2, G := Fh in DTa, Fh
   unsealed, and Rs : T1 := Ds.G Ma2, G := Fs in DTs, Fs sealed by T1. The
   -o summary's walk does not find G and does not read the type of a
   declared module, so it lists the sealed parameters Ra.p and Rs.p, where
   the statement report reads the application through the alias, in the
   body of the functor it names, and names Ra.hax and Rs.hax, as Print
   Assumptions does (misc/statement_report_functor/PAlFun.v, rows F119,
   F120 and F140 of misc/statement_report_functor.sh). *)
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Fh (X : T0). Axiom hax : nat. Definition p := hax. End Fh.
Module Type DTa. Module G := Fh. End DTa.
Declare Module Da : DTa.
Module Ma2. Definition x := 0. End Ma2.
Module Ra : T1 := Da.G Ma2.
Definition fa2 := Ra.p.
Module Fs (X : T0) : T1. Axiom hax : nat. Definition p := hax. End Fs.
Module Type DTs. Module G := Fs. End DTs.
Declare Module Ds : DTs.
Module Rs : T1 := Ds.G Ma2.
Definition fs := Rs.p.
