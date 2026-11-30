(* The statement stands on two of the IMAGE's levels, v and w, which the
   image leaves apart.

   The honest answer leaves it Admitted -- the config permits that axiom --
   and bad-forged proves it by putting v below w, with no Constraint
   command: the Qed records Img.V.v < Img.W.w. The comparator refuses that
   answer, because an answer constraint between two mapped levels must hold
   in the challenge's graph, image levels included (dispatch://BET-1997).
   Under the answer-universe-constraints tolerance it passes, and the
   verdict records the flag. *)

Require Img.V.
Require Img.W.

Theorem thm : forall R : Prop,
    (forall (T : Type@{Img.W.w}) (f : Type@{Img.V.v} -> T),
        (forall A B : Type@{Img.V.v},
            (forall Q : T -> Prop, Q (f A) -> Q (f B)) ->
            forall P : Type@{Img.V.v} -> Prop, P A -> P B) -> R) -> R.
Proof.
Admitted.
