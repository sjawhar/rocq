(* A functor that a copy of a type holds (dispatch://BET-1404, r-join (c);
   the case of BET-2179's deep review,
   dispatch://BET-2179/comment/0c68ff99-c35e-4fd3-9a4a-dbd1712f3c0d, item 3).
   The type USUB writes the functor FF (X : FT) : ST, whose result ST leaves
   q without a body. A sealed Oi : UT (closed hidden body, q := 0) and a
   sealed Oii : UT (hidden body q := a, from the axiom a) hold Sub.FF. The
   alias Ni := Oi.Sub, Nii := Oii.Sub copies USUB, so N.FF is the abstract
   functor USUB writes, with no link to O's own Sub.FF, while the walk reads
   O's hidden implementation for N.FF Z. The field USUB leaves without a
   body, q, is named as an assumption, as the base names it, beside what the
   hidden implementation reaches. The config permits nothing, so an answer
   that proves thmc through Ai.q is refused on the assumption Ai.q, and an
   answer that proves thma through Aii.q is refused on Aii.q or on the axiom
   Aii.a its hidden implementation reaches. The honest answer rests on
   neither. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.
Module Oi : UT.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Oi.
Module Ni := Oi.Sub.
Module Ai := Ni.FF Z.
Module Oii : UT.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oii.
Module Nii := Oii.Sub.
Module Aii := Nii.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof.
Admitted.

Theorem thma : exists n : nat, n = n.
Proof.
Admitted.
