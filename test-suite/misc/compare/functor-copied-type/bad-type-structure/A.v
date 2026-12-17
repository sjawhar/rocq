(* thmc through Rs.q, where Rs := Ns.FF Z, Ns := Os.Sub, and the type UTS of
   the sealed Os writes Sub as a structure, Module Sub. Declare Module FF ...
   End Sub., where UT gives it a type of its own. The environment holds
   Os.Sub as UTS writes it, a structure with no type of its own and none of
   Os's implementation, and Os.Sub.FF with no body, so Ns.FF is a copy of a
   sealed module's type, as Ni.FF is: the report names Rs.q, the field ST
   leaves without a body, which the config does not permit, beside what Os's
   hidden Sub.FF reaches (q := 0). *)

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
Module Type UTS. Module Sub. Declare Module FF (X : FT) : ST. End Sub. End UTS.
Module Os : UTS.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Os.
Module Ns := Os.Sub.
Module Rs := Ns.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Rs.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
