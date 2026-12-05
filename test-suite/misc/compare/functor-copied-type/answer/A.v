(* The honest answer: thmc and thma rest on no axiom. thmc goes through the
   fields of applications, each implemented with q := 0, whose functors are
   no copy of a sealed module's type but one, Rtr's, said below. Three have
   an owner that is not sealed: Ru := Nu.FF Z, Rhu := Hu Z, where the sealed
   Hu holds C := Nu.FF X in its body, and Rur := Nur.FF Z, whose result
   type RT declares the
   submodule Inner. Ou and Our are not sealed, so Nu := Ou.Sub and
   Nur := Our.Sub copy no type: the environment holds each FF with its
   implementation. Rdu := Ndu.FF Z applies the functor of Odu.Sub, a sealed
   structure, Sub : USUB, in a module that is not sealed, which holds its
   implementation; Sgu := Rgu.G Z applies a functor that the result type RTG
   declares, in Rgu := Ngu.FF Z, whose functor has its implementation, as
   Ogu is not sealed; Rdal := Ndal.FF Z, Ndal := Odal.Sub, reaches, through
   the alias Sub := M0 that the type UTA writes, the functor of the sealed
   M0, which holds its implementation; Mhp := Rhp.Ps.FF Z applies a functor
   declared directly in a sealed submodule inside an application of an
   unsealed functor HP; Ohu.R.q and Rhhu.q apply a functor of an unsealed
   module Hid hidden inside a sealed module Ohu or a sealed functor Hhu;
   Sgbu.q and Sgiu.q apply a functor declared in a structure written by
   a sealed functor's result type STB (directly and through an identity
   application J) whose owner Ogbu is not sealed; Sgnu.q applies a functor
   in a submodule declared by Declare Module in a sealed functor's result
   type RTN whose owner is not sealed; Srs.q applies a functor declared
   directly in an ascribed application RS : RTG := H2 Z, and Sars.q the same
   functor through Ars := J3 RS, an identity application, which takes the
   kind of its target; Ohd.R.q and Rhd.q apply a functor declared directly
   in a sealed module two seals deep (in a sealed module and in a sealed
   functor body); Rgt.q and Rge2.q apply a functor in plain structures of
   the body of an application that is not ascribed, RGT := GT1 Z and
   RGE2 := GE2 Z, whose result types write the outer structure as a sealed
   one, Module Sub : UTI. ... End Sub. and Module Sub : UT. ... End Sub.;
   Rnau.q applies a functor declared directly in Nau : USUB := Ou.Sub, an
   ascribed alias of a submodule of Ou, which is not sealed; Rgf.q applies
   Gf := Ou.Sub.FF, an alias of Ou's functor with no type of its own, which
   the environment links to that functor's body; A3.q applies a functor of
   O3, which is not sealed, through Oi3 := IdU2 O3, N3 := Oi3.Sub, an
   identity application I3 and an Include: the kernel's strengthening
   gives Oi3.Sub the type USUB2 that UT2 declares it with, and links it to
   O3.Sub, so it is no sealed owner; Rui.q applies Ou's FF through Nui, a
   module that is not sealed and includes Ou, whose Sub the kernel links to
   Ou.Sub, so it is no owner; and Rtr.q
   applies the one copy, a functor that the type UTTR of the sealed Otr
   defines with a body, q := 0, which stays visible through the functor's
   result type, so the copy names no field. Each application is read
   through that implementation alone, and none names an assumption. *)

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
Module Type RT. Declare Module Inner : ST. End RT.
Module Ou.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ou.
Module Nu := Ou.Sub.
Module Ru := Nu.FF Z.
Module Hu (X : FT) : ST. Module C := Nu.FF X. Definition q := C.q. End Hu.
Module Rhu := Hu Z.
Module Our.
  Module Sub.
    Module FF (X : FT) : RT. Module Inner : ST. Definition q := 0. End Inner. End FF.
  End Sub.
End Our.
Module Nur := Our.Sub.
Module Rur := Nur.FF Z.
Module Odu.
  Module Sub : USUB. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Odu.
Module Ndu := Odu.Sub.
Module Rdu := Ndu.FF Z.
Module Type RTG. Declare Module G (Y : FT) : ST. End RTG.
Module Ogu.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Definition q := 0. End G.
    End FF.
  End Sub.
End Ogu.
Module Ngu := Ogu.Sub.
Module Rgu := Ngu.FF Z.
Module Sgu := Rgu.G Z.
Module M0 : USUB. Module FF (X : FT) : ST. Definition q := 0. End FF. End M0.
Module Type UTA. Module Sub := M0. End UTA.
Module Odal : UTA. Module Sub := M0. End Odal.
Module Ndal := Odal.Sub.
Module Rdal := Ndal.FF Z.
Module HP (Y : FT).
  Module Ps : USUB. Module FF (X : FT) : ST. Definition q := 0. End FF. End Ps.
End HP.
Module Rhp := HP Z.
Module Mhp := Rhp.Ps.FF Z.
Module Type HT. Declare Module R : ST. End HT.
Module Ohu : HT.
  Module Hid.
    Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module R := N.FF Z.
End Ohu.
Module Hhu (X : FT) : ST.
  Module Hid.
    Module Sub. Module FF (X0 : FT) : ST. Definition q := 0. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module C := N.FF X.
  Definition q := C.q.
End Hhu.
Module Rhhu := Hhu Z.
Module Type STB. Module In. Declare Module G (Y : FT) : ST. End In. End STB.
Module J (S : STB) := S.
Module Ogbu.
  Module Sub.
    Module FF (X : FT) : STB.
      Module In. Module G (Y : FT) : ST. Definition q := 0. End G. End In.
    End FF.
  End Sub.
End Ogbu.
Module Rgbu := Ogbu.Sub.FF Z.
Module Sgbu := Rgbu.In.G Z.
Module Rgiu := J Rgbu.
Module Sgiu := Rgiu.In.G Z.
Module Type ITN. Declare Module G (Y : FT) : ST. End ITN.
Module Type RTN. Declare Module Inner : ITN. End RTN.
Module Ognu.
  Module Sub.
    Module FF (X : FT) : RTN.
      Module Inner. Module G (Y : FT) : ST. Definition q := 0. End G. End Inner.
    End FF.
  End Sub.
End Ognu.
Module Rgnu := Ognu.Sub.FF Z.
Module Sgnu := Rgnu.Inner.G Z.
Module H2 (Y : FT).
  Module G (X : FT) : ST. Definition q := 0. End G.
End H2.
Module RS : RTG := H2 Z.
Module Srs := RS.G Z.
Module Ohd : HT.
  Module Hid : HT.
    Module Ps : USUB. Module FF (X : FT) : ST. Definition q := 0. End FF. End Ps.
    Module R := Ps.FF Z.
  End Hid.
  Module R := Hid.R.
End Ohd.
Module Hhd (X : FT) : ST.
  Module Hid : HT.
    Module Ps : USUB. Module FF (X0 : FT) : ST. Definition q := 0. End FF. End Ps.
    Module R := Ps.FF X.
  End Hid.
  Definition q := Hid.R.q.
End Hhd.
Module Rhd := Hhd Z.
Module Type UTI. Module Inner. Declare Module FF (X : FT) : ST. End Inner. End UTI.
Module Type RTI.
  Module Sub : UTI.
    Module Inner. Module FF (X : FT) : ST. Definition q := 1. End FF. End Inner.
  End Sub.
End RTI.
Module GT1 (Y : FT) : RTI.
  Module Sub.
    Module Inner. Module FF (X : FT) : ST. Definition q := 0. End FF. End Inner.
  End Sub.
End GT1.
Module RGT := GT1 Z.
Module Rgt := RGT.Sub.Inner.FF Z.
Module Type UTD2.
  Module Sub : UT.
    Module Sub. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
  End Sub.
End UTD2.
Module GE2 (Y : FT) : UTD2.
  Module Sub.
    Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  End Sub.
End GE2.
Module RGE2 := GE2 Z.
Module Rge2 := RGE2.Sub.Sub.FF Z.
Module Type UTTR.
  Module Sub. Module FF (X : FT). Definition q := 0. End FF. End Sub.
End UTTR.
Module Otr : UTTR.
  Module Sub. Module FF (X : FT). Definition q := 0. End FF. End Sub.
End Otr.
Module Rtr := Otr.Sub.FF Z.
Module J3 (S : RTG) := S.
Module Ars := J3 RS.
Module Sars := Ars.G Z.
Module Nau : USUB := Ou.Sub.
Module Rnau := Nau.FF Z.
Module Gf := Ou.Sub.FF.
Module Rgf := Gf Z.
Module Type USUB2. Declare Module Sub2 : USUB. End USUB2.
Module Type UT2. Declare Module Sub : USUB2. End UT2.
Module O3.
  Module Sub. Module Sub2. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub2. End Sub.
End O3.
Module IdU2 (X : UT2) := X.
Module Oi3 := IdU2 O3.
Module N3 := Oi3.Sub.
Module I3 (X : USUB2) := X.
Module C31 := I3 N3.
Module C32. Include C31. End C32.
Module A3 := C32.Sub2.FF Z.
Module Nui. Include Ou. End Nui.
Module Rui := Nui.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof.
  exists (Ru.q + Rhu.q + Rur.Inner.q + Rdu.q + Sgu.q + Rdal.q + Mhp.q + Ohu.R.q + Rhhu.q + Sgbu.q
          + Sgiu.q + Sgnu.q + Srs.q + Ohd.R.q + Rhd.q + Rgt.q + Rge2.q + Rtr.q + Sars.q + Rnau.q
          + Rgf.q + A3.q + Rui.q).
  reflexivity.
Qed.
Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
