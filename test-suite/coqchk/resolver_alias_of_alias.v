(* N2 := N, an alias of an alias of M, which holds a module type U and a
   functor F: the resolvers of N2 and of the library name U and F at N2.
   rocqchk must accept them. *)

Module Type S0.
End S0.

Module M.
  Module Type U.
  End U.
  Module F (X : S0).
  End F.
End M.

Module N := M.
Module N2 := N.
