(* thmc through S.q, S := Gf Z, where Gf : FUN := Ou.Sub.FF is a functor
   ascribed a type and implemented by an alias: the kernel gives Gf the type
   FUN and no link to Ou's FF, so Gf is a sealed owner and its application
   is one of a functor held only by its type. The report names S.q, the
   field FUN leaves without a body, which the config does not permit, beside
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
Module Type FUN (X : FT). Parameter q : nat. End FUN.
Module Gf : FUN := Ou.Sub.FF.
Module S := Gf Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists S.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
