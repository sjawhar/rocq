(* The library the config declares pre-checked: compare.sh adds it to the
   config's prechecked list, at its sha256, because pre/Shared.vo exists.
   No challenge file Requires it, so the challenge's load does not reach
   it. It puts v below w, two of the image's levels, through y, a level
   of Pre.Pin that neither graph's map holds, and its own level x below z,
   another of the image's. Its file declares neither y nor x as a level
   the challenge's graph holds, so the comparator gives each a node of its
   own, and the path through y still orders v below w. Pre.Pin, which the
   config pre-checks too, is listed after it, so when Shared's constraints
   are added to the reference graph, y is declared there only because
   they name it. *)

Require Img.V.
Require Img.W.
Require Img.Z.
Require Pre.Pin.

Monomorphic Universe x.

Monomorphic Constraint Img.V.v < Pre.Pin.y.
Monomorphic Constraint Pre.Pin.y < Img.W.w.
Monomorphic Constraint x < Img.Z.z.
