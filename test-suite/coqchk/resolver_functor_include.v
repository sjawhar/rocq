(* The body of F aliases its parameter, E := X, and M := F A applies F to
   A, which includes B: the resolver of M has the entry
   M.E.extra -> B.extra, a name that the type T of M.E does not declare.
   rocqchk must accept it, since B.extra is declared. *)

Module Type T.
  Parameter t : nat.
End T.

Module B.
  Definition t : nat := 0.
  Definition extra : nat := 1.
End B.

Module A.
  Include B.
End A.

Module F (X : T).
  Module E := X.
End F.

Module M := F A.
