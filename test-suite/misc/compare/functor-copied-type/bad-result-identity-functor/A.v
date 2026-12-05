(* thmc through Sgi.q, where Sgi := Rgi.In.G Z, Rgi := J Rgb, J (S : STB) := S,
   Rgb := Ngb.FF Z, Ngb := Ogb.Sub, with the type UTB of the sealed Ogb
   declaring Sub, whose functor FF has the result type STB writing
   Module In. Declare Module G (Y : FT) : ST. End In.. The identity
   application Rgi := J Rgb leads to the copy Rgb, whose type STB writes In
   and its functor G: the report names Sgi.q, the field ST leaves without a
   body, which the config does not permit, beside what Ogb's hidden G
   reaches (q := 0). *)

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
Module Type STB.
  Module In. Declare Module G (Y : FT) : ST. End In.
End STB.
Module Type USB. Declare Module FF (X : FT) : STB. End USB.
Module Type UTB. Declare Module Sub : USB. End UTB.
Module Ogb : UTB.
  Module Sub.
    Module FF (X : FT) : STB.
      Module In. Module G (Y : FT) : ST. Definition q := 0. End G. End In.
    End FF.
  End Sub.
End Ogb.
Module Ngb := Ogb.Sub.
Module Rgb := Ngb.FF Z.
Module J (S : STB) := S.
Module Rgi := J Rgb.
Module Sgi := Rgi.In.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists Sgi.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
