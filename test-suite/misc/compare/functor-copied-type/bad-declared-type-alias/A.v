(* thmc through S.q, S := De.E.Sub.FF Z, where the declared De : DTE has the
   type DTE, which writes E : UT := Ou, an ascribed alias of the module Ou,
   which is not sealed. De is held only by its type, so De.E.Sub.FF is a copy
   of a sealed module's type, though the walk reaches its declaration as
   Ou.Sub.FF through the alias the type writes: the report names S.q, the
   field ST leaves without a body, which the config does not permit, beside
   what Ou's FF reaches (q := 0). *)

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
Module Ou.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ou.
Module Type DTE. Module E : UT := Ou. End DTE.
Declare Module De : DTE.
Module S := De.E.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists S.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
