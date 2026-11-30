(* The library the config declares pre-checked: compare.sh adds it to the
   config's prechecked list, at its sha256, because pre/Shared.vo exists.
   No challenge file Requires it, so the challenge's load does not reach
   it. It puts v below w, two of the image's levels, and its own level x
   below z, another of the image's. *)

Require Img.V.
Require Img.W.
Require Img.Z.

Monomorphic Universe x.

Monomorphic Constraint Img.V.v < Img.W.w.
Monomorphic Constraint x < Img.Z.z.
