(* The Axioms summary of applications of functors that an Include brings
   into a module, each functor's body hidden by a seal, whose q rests on its
   axiom a. R := N.F Z, where N includes C := A and the sealed A : S hides
   F's body; Rc := Oc.Sub.FF Z, where Oc includes the sealed O : UT, which
   hides Sub.FF's body. The kernel records the included functor N.F at its
   own name, as S declares it, with no body and no link to A's
   implementation, so the summary lists R.q; it makes the included Oc.Sub an
   alias of O.Sub, which the walk follows to O's implementation of Sub.FF, so
   it lists Rc.a. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type S. Declare Module F (X : FT) : ST. End S.
Module A : S. Module F (X : FT) : ST. Axiom a : nat. Definition q := a. End F. End A.
Module C := A.
Module N. Include C. End N.
Module R := N.F Z.
Definition r := R.q.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.
Module O : UT.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End O.
Module Oc. Include O. End Oc.
Module Rc := Oc.Sub.FF Z.
Definition rc := Rc.q.
