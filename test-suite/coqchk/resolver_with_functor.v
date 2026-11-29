(* T' is T with Module F := G, where the functor G includes B: the resolver
   of T' has the entry T'.F.x -> B.x, a name in the body of the functor
   T'.F. rocqchk must accept it, since B.x is declared. *)

Module Type S0.
End S0.

Module Type T0.
End T0.

Module Type T.
  Declare Module F (X : S0) : T0.
End T.

Module B.
  Definition x : nat := 0.
End B.

Module G (X : S0).
  Include B.
End G.

Module Type T' := T with Module F := G.
