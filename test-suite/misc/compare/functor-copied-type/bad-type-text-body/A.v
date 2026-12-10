(* thmc through Rb.q, Rb := Ob.Sub.FF Z, where the type UTB1 of the sealed
   Ob writes Sub as a structure and defines its functor FF with the body
   q := 1 under FF's own result type ST. Ob.Sub is a submodule of the sealed
   owner's type, so FF's entry comes from that text, which ST seals: Rb.q
   has no body in the environment, while the walk reads Ob's hidden FF,
   which the kernel's term was not typed against. So Ob.Sub.FF is a copy of
   a sealed module's type: the report names Rb.q, the field ST leaves
   without a body, which the config does not permit, beside what the hidden
   FF reaches (q := 0). *)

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
Module Type UTB1.
  Module Sub. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
End UTB1.
Module Ob : UTB1.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ob.
Module Rb := Ob.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rb.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
