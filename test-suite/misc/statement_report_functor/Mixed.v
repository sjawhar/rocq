(* Row F599 (mixed) of misc/statement_report_functor.sh, in the library
   T.Mixed: one closure that reads F596's statement, which reads no functor
   application, and F598's, which reads an identity application. The rule
   that follows an alias's chain to its end is decided path by path, by the
   walks on the way to each alias, not for the whole closure: the report
   names the union of the two rows' lines, T.O3_0626147.M1.Sub1.f0 alone
   from the first, as the base checker does, and T.O3_0626247.M1.Sub1.f0
   and T.O3_0626247.M2.Sub1.f0 from the second. fst keeps the statement a
   nat, as the -compare theorem needs. Print Assumptions is closed
   (pinned). *)
Set Printing Fully Qualified.
Require T.O3_0626147 T.O3_0626247.
Definition mixed : nat := fst (T.O3_0626147.s, T.O3_0626247.s).
Print Assumptions mixed.
