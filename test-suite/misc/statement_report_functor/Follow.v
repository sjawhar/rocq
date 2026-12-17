(* Rows S35 to S42 of misc/statement_report_functor.sh, library T.Follow,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   follow): M's resolver maps M to X. M holds one functor and no constant,
   so the forged entry renames no constant.

   P := M.Id2 Tm. The ascribed identity Id3 makes X := Id3 P.Sub.Y an
   application the walk resolves, not a kernel alias it bypasses. The
   debug follow-up for X must wait until P's resolution returns: otherwise
   it reads P.Sub.Y's entry while P is marked and caches fields of P.Sub
   under that re-entry answer. sp := P.p does not already have an outer
   lookup of P.Sub which could overwrite those cached fields. sc must
   name Tm.Sub.c, not P.Sub.c, in every request order and debug mode. *)
Inductive unit : Set := tt.
Module Type YT. Parameter d : unit. End YT.
Module Type SubT. Declare Module Y : YT. Parameter c : unit. End SubT.
Module Type FT. Parameter p : unit. Declare Module Sub : SubT. End FT.
Module Tm.
 Definition p := tt.
 Module Sub. Module Y. Definition d := tt. End Y. Axiom c : unit. End Sub.
End Tm.
Module M. Module Id2 (A : FT) : FT := A. End M.
Module P := M.Id2 Tm.
Module Id3 (B : YT) : YT := B.
Module X := Id3 P.Sub.Y.
Definition sp := P.p.
Definition sc := P.Sub.c.
Definition sx := X.d.
