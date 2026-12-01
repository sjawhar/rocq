(* The library of misc/rocqchk_mexpr_apply.sh, compiled with rocq compile
   -noinit. forge.ml rewrites the functor application that defines R so that
   its argument is the module MexprApply.MApply.Nowhere, which no library
   holds. *)

Module Type Arg. End Arg.

Module A : Arg. End A.

Module F (P : Arg). End F.

Module R := F A.
