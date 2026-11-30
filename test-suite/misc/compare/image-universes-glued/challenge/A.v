(* The same statement as image-universes, where the image's Glue already
   relates v and w. The answer's Qed records v < w, and the comparator
   compares it as it compares every answer constraint between mapped
   levels. It passes, because Glue, which the challenge Requires, already
   holds that order. *)

Require Img.Glue.
Require Img.V.
Require Img.W.

Theorem thm : forall R : Prop,
    (forall (T : Type@{Img.W.w}) (f : Type@{Img.V.v} -> T),
        (forall A B : Type@{Img.V.v},
            (forall Q : T -> Prop, Q (f A) -> Q (f B)) ->
            forall P : Type@{Img.V.v} -> Prop, P A -> P B) -> R) -> R.
Proof.
Admitted.
