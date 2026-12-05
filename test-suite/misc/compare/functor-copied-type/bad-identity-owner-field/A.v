(* thmc through Sasp.q, Sasp := Asp.Ps.FF Z, where Asp := J4 RSP is an
   identity application of the ascribed application RSP : RTP := H3 Z, and
   RTP declares Ps. The walk keeps the sealed owner RSP on the path through
   the identity application, so Ps is a submodule of its type and Ps.FF is
   a copy of a sealed module's type, as it is for RSP.Ps.FF Z: the report
   names Sasp.q, the field ST leaves without a body, which the config does
   not permit, beside what H3's Ps.FF reaches (q := 0). *)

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
Module Type RTP. Declare Module Ps : USUB. End RTP.
Module H3 (Y : FT).
  Module Ps : USUB. Module FF (X : FT) : ST. Definition q := 0. End FF. End Ps.
End H3.
Module RSP : RTP := H3 Z.
Module J4 (S : RTP) := S.
Module Asp := J4 RSP.
Module Sasp := Asp.Ps.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Sasp.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
