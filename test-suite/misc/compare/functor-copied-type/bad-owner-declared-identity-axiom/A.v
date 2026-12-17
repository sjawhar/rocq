(* thma through Rix.q, Rix := Nix.D.Sub.FF Z, where the sealed Nix : UTD
   declares D : DTix in its implementation, DTix writes
   Module Sub := IdSix Oux.Sub, an identity application of the submodule of
   the module Oux, which is not sealed, and UTD holds D : DTH, whose
   Sub : USUB declares FF with no body. UTD alone holds D and its Sub, so FF
   is a copy of a sealed module's type though the walk reaches Oux.Sub.FF
   through the identity application DTix writes ([seals_reached] in
   checker/mod_impl.ml): the report names Rix.q, the field ST leaves
   without a body, and Rix.a, the axiom FF's body reaches, which the config
   does not permit. *)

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
Module Type DTH. Declare Module Sub : USUB. End DTH.
Module Type UTD. Declare Module D : DTH. End UTD.
Module IdSix (X : USUB) := X.
Module Oux.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oux.
Module Type DTix. Module Sub := IdSix Oux.Sub. End DTix.
Module Nix : UTD. Declare Module D : DTix. End Nix.
Module Rix := Nix.D.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rix.q. reflexivity. Qed.
