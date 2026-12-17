(* thma through A0a.In.q, A0a := HBa Z, the route of
   bad-enclosing-alias-application, where Oua's FF defines In.q from the
   axiom a. The report names both A0a.Cb.In.q, the field ST leaves without
   a body, and A0a.Cb.In.a, the axiom the implementation reaches; the config
   permits neither. *)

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
Module Biga.
  Module Oua (Yq : FT).
    Module Sub.
      Module FF (X : FT) : STB. Module In : ST. Axiom a : nat. Definition q := a. End In. End FF.
    End Sub.
  End Oua.
  Module Oa : UTB := Oua Z.
End Biga.
Module Bga := Biga.
Module Na := Bga.Oa.Sub.
Module HBa (Xp : FT) : STB. Module Cb := Na.FF Xp. Module In : ST. Definition q := Cb.In.q. End In. End HBa.
Module A0a := HBa Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thma : exists n : nat, n = n.
Proof. exists A0a.In.q. reflexivity. Qed.
