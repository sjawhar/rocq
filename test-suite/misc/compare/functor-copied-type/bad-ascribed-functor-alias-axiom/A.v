(* thma through Sa.q, Sa := Gfa Z, with Gfa : FUN := Oua.Sub.FF, a functor
   ascribed a type and implemented by an alias, and Oua's FF defines q from
   the axiom a. A functor ascribed a type is no sealed owner: the walk
   follows the alias to Oua's FF, which is not sealed, and the report names
   Sa.a, the axiom that body reaches, and no field of FUN; the config does
   not permit it. functor-ascribed-functor holds the honest forms. *)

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
Module Oua.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oua.
Module Type FUN (X : FT). Parameter q : nat. End FUN.
Module Gfa : FUN := Oua.Sub.FF.
Module Sa := Gfa Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sa.q. reflexivity. Qed.
