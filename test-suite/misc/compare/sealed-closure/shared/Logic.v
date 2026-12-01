(* Two library axioms of the image, as a library root such as Stdlib gives
   them. The config permits propositional_extensionality, not classic. *)

Axiom classic : forall P : Prop, P \/ ~ P.
Axiom propositional_extensionality : forall P Q : Prop, (P <-> Q) -> P = Q.
