(* The statement stands on two of the IMAGE's levels, v and w, which the
   image leaves apart. The config permits thm as an axiom.

   The honest answer leaves thm Admitted and declares a level x of its
   own, with v below it. No compared declaration names x, so x is not in
   the level map and that order is not compared: the answer passes.

   bad-forged proves thm by putting v below w, with no Constraint command:
   the Qed records Img.V.v < Img.W.w. Both levels are mapped and the
   challenge's graph leaves them apart, so the comparator refuses it
   (dispatch://BET-1997). Under the answer-universe-constraints tolerance
   it passes and the verdict records the flag; the honest answer passes
   under it with no flag.

   bad-routed is the honest answer with x also put below w. The answer's
   graph then orders v below w through x; the projection onto the mapped
   levels reads v < w, and the comparator refuses it as it refuses
   bad-forged. *)

Require Img.V.
Require Img.W.

Theorem thm : forall R : Prop,
    (forall (T : Type@{Img.W.w}) (f : Type@{Img.V.v} -> T),
        (forall A B : Type@{Img.V.v},
            (forall Q : T -> Prop, Q (f A) -> Q (f B)) ->
            forall P : Type@{Img.V.v} -> Prop, P A -> P B) -> R) -> R.
Proof.
Admitted.
