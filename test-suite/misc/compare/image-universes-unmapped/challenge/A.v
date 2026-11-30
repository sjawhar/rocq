(* The statement of image-universes, over two of the image's levels, v and
   w, which the image leaves apart.

   The honest answer declares a level x of its own and puts v below it. No
   compared declaration names x, so x is not in the level map and that
   constraint is not compared. bad-routed also puts x below w: the answer's
   graph then orders v below w through x, the projection onto the mapped
   levels reads v < w, and the comparator refuses it, as it refuses
   image-universes' bad-forged (dispatch://BET-1997). *)

Require Img.V.
Require Img.W.

Theorem thm : forall R : Prop,
    (forall (T : Type@{Img.W.w}) (f : Type@{Img.V.v} -> T),
        (forall A B : Type@{Img.V.v},
            (forall Q : T -> Prop, Q (f A) -> Q (f B)) ->
            forall P : Type@{Img.V.v} -> Prop, P A -> P B) -> R) -> R.
Proof.
Admitted.
