(* Rows F823 and F824 of misc/statement_report_functor.sh: a chain of
   typed manifests, each written in a declared module's type, which the
   kernel does not check: D1's type writes K : KT := D2.K, D2's writes
   K : KT := D3.K and D3's writes K : KT := Y, where Y.c := ax. s reads
   R.K.c, R := Id D1, so the base's reading applies a functor and the
   r-same flag of s is set. No manifest of the chain binds an
   implementation, so each K.c is the parameter KT declares, which closes
   nothing (rule 4), and the report names D1.K.c, D2.K.c and D3.K.c beside
   ax, what Y reaches (F823). sd reads D1.K.c with no application: its
   flag is clear and its report is the base's, ax (F824). Print
   Assumptions names ax for both. *)
Set Printing Fully Qualified.
Module Type KT. Parameter c : nat. End KT.
Axiom ax : nat.
Module Y. Definition c : nat := ax. End Y.
Module Type DT3. Module K : KT := Y. End DT3.
Declare Module D3 : DT3.
Module Type DT2. Module K : KT := D3.K. End DT2.
Declare Module D2 : DT2.
Module Type DT1. Module K : KT := D2.K. End DT1.
Declare Module D1 : DT1.
Module Id (X : DT1) := X.
Module R := Id D1.
Definition s : nat := R.K.c.
Definition sd : nat := D1.K.c.
Print Assumptions s.
Print Assumptions sd.
