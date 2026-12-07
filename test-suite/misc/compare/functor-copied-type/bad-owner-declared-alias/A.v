(* thmc through Rdc.q, Rdc := Ndc.D.Sub.FF Z, where the sealed Ndc : UTD
   declares D : DTc in its implementation, DTc writes Module Sub := Ouc.Sub
   for the module Ouc, which is not sealed, and UTD holds D : DTH, whose
   Sub : USUB declares FF with no body. UTD alone holds D and its Sub, so FF
   is a copy of a sealed module's type though the walk reaches Ouc.Sub.FF
   through the alias DTc writes ([seals_reached] in checker/mod_impl.ml):
   the report names Rdc.q, the field ST leaves without a body, which the
   config does not permit. *)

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
Module Ouc. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ouc.
Module Type DTc. Module Sub := Ouc.Sub. End DTc.
Module Ndc : UTD. Declare Module D : DTc. End Ndc.
Module Rdc := Ndc.D.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rdc.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
