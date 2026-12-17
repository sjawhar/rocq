(* thmc through A0.In.q, A0 := HB Z, where HB's body reads Cb := N.FF Xp with
   N := Bg.O.Sub, Bg := Big an alias of the module that encloses
   O : UTB := Ou Z, an ascribed application. The kernel links Bg.O to
   Big.O, and the walk follows that link to the sealed owner O, so N.FF is a
   copy of a sealed module's type. The report names A0.Cb.In.q, the field
   ST leaves without a body, which the config does not permit, beside what
   Ou's FF reaches (q := 0). *)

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
Module Type STB. Declare Module In : ST. End STB.
Module Type USUBB. Declare Module FF (X : FT) : STB. End USUBB.
Module Type UTB. Declare Module Sub : USUBB. End UTB.
Module Big.
  Module Ou (Yq : FT).
    Module Sub. Module FF (X : FT) : STB. Module In : ST. Definition q := 0. End In. End FF. End Sub.
  End Ou.
  Module O : UTB := Ou Z.
End Big.
Module Bg := Big.
Module N := Bg.O.Sub.
Module HB (Xp : FT) : STB. Module Cb := N.FF Xp. Module In : ST. Definition q := Cb.In.q. End In. End HB.
Module A0 := HB Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists A0.In.q. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
