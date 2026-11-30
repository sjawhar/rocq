(* A file of the task that the answer leaves unchanged. It puts v below w,
   two of the image's levels. A.vo, the config's one challenge file, does
   not Require it, so the challenge's load does not reach it. Only a
   config that lists it, as the case's config does, makes its order
   count. *)

Require Img.V.
Require Img.W.

Monomorphic Constraint Img.V.v < Img.W.w.
