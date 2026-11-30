(* The agent's own file asserts an order between two of the image's levels,
   Img.Base.b < Img.Third.t, which the image does not hold. Both levels are
   mapped, since the statements stand on them, so the comparator refuses it
   (dispatch://BET-1997). *)

Require Img.Glue.
Require Img.Third.

Monomorphic Constraint Img.Base.b < Img.Third.t.

Definition unused := Img.Extra.Other.
