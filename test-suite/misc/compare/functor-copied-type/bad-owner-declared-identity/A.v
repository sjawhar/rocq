(* thmc through Ric.q, Ric := Nic.D.Sub.FF Z, where the sealed Nic : UTD
   declares D : DTic in its implementation, DTic writes
   Module Sub := IdSic Ouc.Sub, an identity application of the submodule of
   the module Ouc, which is not sealed, and UTD holds D : DTH, whose
   Sub : USUB declares FF with no body. UTD alone holds D and its Sub, so FF
   is a copy of a sealed module's type though the walk reaches Ouc.Sub.FF
   through the identity application DTic writes ([seals_reached] in
   checker/mod_impl.ml): the report names Ric.q, the field ST leaves
   without a body, which the config does not permit. *)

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
Module IdSic (X : USUB) := X.
Module Ouc. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ouc.
Module Type DTic. Module Sub := IdSic Ouc.Sub. End DTic.
Module Nic : UTD. Declare Module D : DTic. End Nic.
Module Ric := Nic.D.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Ric.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
