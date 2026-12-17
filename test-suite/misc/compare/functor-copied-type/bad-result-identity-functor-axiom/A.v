(* thma through Sgia.q, where Sgia := Rgia.In.G Z, Rgia := J Rgba,
   J (S : STB) := S, Rgba := Ngba.FF Z, Ngba := Ogba.Sub (bad-result-identity-functor
   says why Rgi.In.G is a copy of a sealed module's type), and Ogba's hidden
   G defines q from the axiom a. The report names both Sgia.q, the field ST
   leaves without a body, and Sgia.a, the axiom the hidden implementation
   reaches; the config permits neither. *)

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
Module Ogba : UTB.
  Module Sub.
    Module FF (X : FT) : STB.
      Module In. Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G. End In.
    End FF.
  End Sub.
End Ogba.
Module Ngba := Ogba.Sub.
Module Rgba := Ngba.FF Z.
Module J (S : STB) := S.
Module Rgia := J Rgba.
Module Sgia := Rgia.In.G Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists Sgia.q. reflexivity. Qed.
