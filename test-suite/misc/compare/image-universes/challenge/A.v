(* The statement stands on two of the IMAGE's levels, v and w, which the
   image leaves apart. An answer constraint between two mapped levels
   must hold in the challenge's graph, image levels included
   (dispatch://BET-1997). thm2 stands on no level: each refused answer
   fails every theorem, thm2 as well as thm.

   answer       leaves thm and thm2 Admitted (permitted), with an order on
                a level the map does not hold: not compared, passes
   bad-forged   its Qed puts v below w: refused; passes under the
                answer-universe-constraints tolerance, which it records
   bad-routed   puts v below w through that unmapped level: refused
   bad-le       a Constraint puts v at or below w: refused
   bad-eq       a Constraint makes v and w equal: refused *)

Require Img.V.
Require Img.W.

Theorem thm : forall R : Prop,
    (forall (T : Type@{Img.W.w}) (f : Type@{Img.V.v} -> T),
        (forall A B : Type@{Img.V.v},
            (forall Q : T -> Prop, Q (f A) -> Q (f B)) ->
            forall P : Type@{Img.V.v} -> Prop, P A -> P B) -> R) -> R.
Proof.
Admitted.

Theorem thm2 : True.
Proof.
Admitted.
