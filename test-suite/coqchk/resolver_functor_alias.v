(* The body of F aliases its parameter, E := X, and M := F A applies F to
   A, which holds K := Q and L := Corelib.Init.Peano: the resolver of M has
   the entries M.E.K -> Q and M.E.L -> Corelib.Init.Peano, whose targets
   have other labels. rocqchk must accept them, since Q is a module and
   Corelib.Init.Peano a library. misc/rocqchk_resolver_entries.sh forges
   this library. *)

Module Type T.
End T.

Module Q.
  Definition q := 0.
End Q.

Module A.
  Module K := Q.
  Module L := Corelib.Init.Peano.
End A.

Module F (X : T).
  Module E := X.
End F.

Module M := F A.
