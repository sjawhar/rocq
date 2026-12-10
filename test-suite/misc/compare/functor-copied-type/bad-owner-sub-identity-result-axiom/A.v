(* thma through Rgx.C.q, where Rgx := Ngx.G Z applies, outside the sealed
   Ngx : UTG, the functor G (X : FT) : GT that Ngx declares, whose body
   writes C := Sub.FF X, and Ngx writes Module Sub := IdSx Oux.Sub. The walk
   reads Sub in Ngx's type, also for an application written inside its
   implementation, a limit that fails closed, though the kernel typed it
   against the implementation's Sub, so the functor that the application
   applies is a copy of USUB's FF, held only by that type. The report names
   Rgx.C.a and Rgx.C.q, which the config does not permit. *)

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
Module Type GT. Declare Module C : ST. End GT.
Module Type UTG. Declare Module Sub : USUB. Declare Module G (X : FT) : GT. End UTG.
Module Oux. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oux.
Module IdSx (X : USUB) := X.
Module Ngx : UTG.
  Module Sub := IdSx Oux.Sub.
  Module G (X : FT) : GT. Module C := Sub.FF X. End G.
End Ngx.
Module Rgx := Ngx.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Rgx.C.q. reflexivity. Qed.
