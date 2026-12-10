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
   Ou.Sub, so it is no owner, and Riui.q and Rsui.q through the identity
   applications IdUc Nui and IdSc Nui.Sub; Nci1.c to Nci4.c and Ncui.c are
   fields of sealed owners Nci<n> : UTC (and of the unsealed Ncui) that
   give Sub by an Include, an alias, an identity application or a hidden
   sibling and define c := R.q with R := Sub.FF Z inside their
   implementation. The walk reads Sub in a sealed owner's type also for an
   application written inside its implementation, a limit that fails
   closed, so thmc goes through Ncui.c and not Nci1.c to Nci4.c, nor any
   sealed form below, which each name q, only through their unsealed
   controls (Bhu, Bgu, Bru, Bdu, Bpu, Eu, Fsu, HEu, Nbu, N4u); the sealed
   forms are kept as the record of that limit: Ch<n>.R.q and Cg<n>.C.q read
   the body of a functor that the owner Bh<n> : UTHB or Bg<n> : UTGB declares, applied
   outside it, Br<n>.R.q an application that the owner's type writes as
   its implementation does, and Cd<n>.R.q goes through Cd<n> := Bd<n>, an
   alias of the owner; Bp.c is the field c := R.q of Bp : UTC, whose Sub
   is a structure, and Bpu.c the same unsealed; Bk.KK.R.q reads the body
   of KB, declared outside the sealed Bk and applied inside it to its Sub
   at Bk.KK, below Bk; Ei<n>.Rgi.C.q apply G2, which Ei<n> : UTG2B
   declares, to Ei<n>'s own Sub inside its implementation, and RGEu.C.q the
   same G2 of the unsealed Eu applied outside it; XE<n>.R.q and RE<n>.Na.R.q
   read R := Sub.FF Y written inside a sealed Na : UTDB that the functor
   HE<n> declares, and XEu.R.q the same unsealed, XIE<n>.R.q the same
   through IdDB RE<n>.Na, an identity application; RFs<n>.C.q read the body
   of G, which Fs<n> : UTGB declares and which reaches Sub through an alias
   S2 := Sub that it writes itself, applied outside Fs<n>; RNbu.C.q and
   RN4u.KK.C.q reach the parameter of a functor of the unsealed Nbu or N4u,
   applied outside it to its Sub, through an alias in a submodule of the
   body, Module S. Module Y := X. End S.; Rud.q and Riud.q read a functor
   through a module that Nud and Niud, which are not sealed, declare with a
   type that gives Sub by an alias, DTu's Module Sub := Ou.Sub, or by an
   identity application, DTiu's Module Sub := IdSc Ou.Sub (their sealed
   forms are bad-owner-declared-alias and bad-owner-declared-identity);
   and Rtr.q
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
Module IdUc (X : UT) := X.
Module IdSc (X : USUB) := X.
Module Aiui := IdUc Nui.
Module Riui := Aiui.Sub.FF Z.
Module Asui := IdSc Nui.Sub.
Module Rsui := Asui.FF Z.
Module Type UTC. Declare Module Sub : USUB. Parameter c : nat. End UTC.
Module Nci1 : UTC. Include Ou. Module R := Sub.FF Z. Definition c := R.q. End Nci1.
Module Nci2 : UTC. Module Sub := Ou.Sub. Module R := Sub.FF Z. Definition c := R.q. End Nci2.
Module Nci3 : UTC. Module Sub := IdSc Ou.Sub. Module R := Sub.FF Z. Definition c := R.q. End Nci3.
Module Nci4 : UTC.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Nci4.
Module Ncui. Include Ou. Module R := Sub.FF Z. Definition c := R.q. End Ncui.

Module Type STRB. Declare Module R : ST. End STRB.
Module Type UTHB. Declare Module Sub : USUB. Declare Module H (Y : FT) : STRB. End UTHB.
Module Bh1 : UTHB. Include Ou. Module H (Y : FT). Module R := Sub.FF Y. End H. End Bh1.
Module Bh2 : UTHB. Module Sub := Ou.Sub. Module H (Y : FT). Module R := Sub.FF Y. End H. End Bh2.
Module Bh3 : UTHB. Module Sub := IdSc Ou.Sub. Module H (Y : FT). Module R := Sub.FF Y. End H. End Bh3.
Module Bh4 : UTHB.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module H (Y : FT). Module R := Sub.FF Y. End H.
End Bh4.
Module Bhu. Include Ou. Module H (Y : FT). Module R := Sub.FF Y. End H. End Bhu.
Module Ch1 := Bh1.H Z.
Module Ch2 := Bh2.H Z.
Module Ch3 := Bh3.H Z.
Module Ch4 := Bh4.H Z.
Module Chu := Bhu.H Z.
Module Type GTB. Declare Module C : ST. End GTB.
Module Type UTGB. Declare Module Sub : USUB. Declare Module G (X : FT) : GTB. End UTGB.
Module Bg1 : UTGB. Include Ou. Module G (X : FT) : GTB. Module C := Sub.FF X. End G. End Bg1.
Module Bg2 : UTGB. Module Sub := Ou.Sub. Module G (X : FT) : GTB. Module C := Sub.FF X. End G. End Bg2.
Module Bg3 : UTGB. Module Sub := IdSc Ou.Sub. Module G (X : FT) : GTB. Module C := Sub.FF X. End G. End Bg3.
Module Bg4 : UTGB.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G (X : FT) : GTB. Module C := Sub.FF X. End G.
End Bg4.
Module Bgu. Include Ou. Module G (X : FT) : GTB. Module C := Sub.FF X. End G. End Bgu.
Module Cg1 := Bg1.G Z.
Module Cg2 := Bg2.G Z.
Module Cg3 := Bg3.G Z.
Module Cg4 := Bg4.G Z.
Module Cgu := Bgu.G Z.
Module Type UTRB. Declare Module Sub : USUB. Module R := Sub.FF Z. End UTRB.
Module Br1 : UTRB. Include Ou. Module R := Sub.FF Z. End Br1.
Module Br2 : UTRB. Module Sub := Ou.Sub. Module R := Sub.FF Z. End Br2.
Module Br3 : UTRB. Module Sub := IdSc Ou.Sub. Module R := Sub.FF Z. End Br3.
Module Br4 : UTRB.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
End Br4.
Module Bru. Include Ou. Module R := Sub.FF Z. End Bru.
Module Type UTDB. Declare Module Sub : USUB. Declare Module R : ST. End UTDB.
Module Bd1 : UTDB. Include Ou. Module R := Sub.FF Z. End Bd1.
Module Bd2 : UTDB. Module Sub := Ou.Sub. Module R := Sub.FF Z. End Bd2.
Module Bd3 : UTDB. Module Sub := IdSc Ou.Sub. Module R := Sub.FF Z. End Bd3.
Module Bd4 : UTDB.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
End Bd4.
Module Bdu. Include Ou. Module R := Sub.FF Z. End Bdu.
Module Cd1 := Bd1.
Module Cd2 := Bd2.
Module Cd3 := Bd3.
Module Cd4 := Bd4.
Module Cdu := Bdu.
Module Bp : UTC.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Bp.
Module Bpu.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Bpu.
Module KB (X : USUB). Module R := X.FF Z. End KB.
Module Type UTKB. Declare Module Sub : USUB. Declare Module KK : STRB. End UTKB.
Module Bk : UTKB. Include Ou. Module KK := KB Sub. End Bk.

Module Type UTG2B. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GTB. Declare Module Rgi : GTB. End UTG2B.
Module Ei1 : UTG2B.
  Include Ou.
  Module G2 (X : USUB) : GTB. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Ei1.
Module Ei2 : UTG2B.
  Module Sub := Ou.Sub.
  Module G2 (X : USUB) : GTB. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Ei2.
Module Ei3 : UTG2B.
  Module Sub := IdSc Ou.Sub.
  Module G2 (X : USUB) : GTB. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Ei3.
Module Ei4 : UTG2B.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GTB. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Ei4.
Module Eu. Include Ou. Module G2 (X : USUB) : GTB. Module C := X.FF Z. End G2. End Eu.
Module RGEu := Eu.G2 Eu.Sub.
Module HE1 (Y : FT).
  Module Na : UTDB. Include Ou. Module R := Sub.FF Y. End Na.
End HE1.
Module RE1 := HE1 Z.
Module XE1 := RE1.Na.
Module HE2 (Y : FT).
  Module Na : UTDB. Module Sub := Ou.Sub. Module R := Sub.FF Y. End Na.
End HE2.
Module RE2 := HE2 Z.
Module XE2 := RE2.Na.
Module HE3 (Y : FT).
  Module Na : UTDB. Module Sub := IdSc Ou.Sub. Module R := Sub.FF Y. End Na.
End HE3.
Module RE3 := HE3 Z.
Module XE3 := RE3.Na.
Module HE4 (Y : FT).
  Module Na : UTDB.
    Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
    Module Sub := Hid.
    Module R := Sub.FF Y.
  End Na.
End HE4.
Module RE4 := HE4 Z.
Module XE4 := RE4.Na.
Module HEu (Y : FT).
  Module Na. Include Ou. Module R := Sub.FF Y. End Na.
End HEu.
Module REu := HEu Z.
Module XEu := REu.Na.

Module Fs1 : UTGB. Include Ou. Module G (X : FT) : GTB. Module S2 := Sub. Module C := S2.FF X. End G. End Fs1.
Module RFs1 := Fs1.G Z.
Module Fs2 : UTGB.
  Module Sub := Ou.Sub.
  Module G (X : FT) : GTB. Module S2 := Sub. Module C := S2.FF X. End G.
End Fs2.
Module RFs2 := Fs2.G Z.
Module Fs3 : UTGB.
  Module Sub := IdSc Ou.Sub.
  Module G (X : FT) : GTB. Module S2 := Sub. Module C := S2.FF X. End G.
End Fs3.
Module RFs3 := Fs3.G Z.
Module Fs4 : UTGB.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G (X : FT) : GTB. Module S2 := Sub. Module C := S2.FF X. End G.
End Fs4.
Module RFs4 := Fs4.G Z.
Module Fsu. Include Ou. Module G (X : FT) : GTB. Module S2 := Sub. Module C := S2.FF X. End G. End Fsu.
Module RFsu := Fsu.G Z.
Module IdDB (X : UTDB) := X.
Module XIE1 := IdDB RE1.Na.
Module XIE2 := IdDB RE2.Na.
Module XIE3 := IdDB RE3.Na.
Module XIE4 := IdDB RE4.Na.
Module XIEu := IdDB REu.Na.

Module Nbu. Include Ou.
  Module G2 (X : USUB) : GTB. Module S. Module Y := X. End S. Module C := S.Y.FF Z. End G2.
End Nbu.
Module RNbu := Nbu.G2 Nbu.Sub.
Module N4u. Include Ou.
  Module G2 (X : USUB) : GTB. Module C := X.FF Z. End G2.
  Module G4 (X : USUB). Module S. Module Y := X. End S. Module KK := G2 S.Y. End G4.
End N4u.
Module RN4u := N4u.G4 N4u.Sub.
Module Type DTu. Module Sub := Ou.Sub. End DTu.
Module Type DTiu. Module Sub := IdSc Ou.Sub. End DTiu.
Module Nud. Declare Module D : DTu. End Nud.
Module Rud := Nud.D.Sub.FF Z.
Module Niud. Declare Module D : DTiu. End Niud.
Module Riud := Niud.D.Sub.FF Z.

Theorem thmc : exists n : nat, n = n.
Proof.
  exists (Ru.q + Rhu.q + Rur.Inner.q + Rdu.q + Sgu.q + Rdal.q + Mhp.q + Ohu.R.q + Rhhu.q + Sgbu.q
          + Sgiu.q + Sgnu.q + Srs.q + Ohd.R.q + Rhd.q + Rgt.q + Rge2.q + Rtr.q + Sars.q + Rnau.q + Rgf.q
          + A3.q + Rui.q + Riui.q + Rsui.q + Ncui.c + Chu.R.q + Cgu.C.q + Bru.R.q + Cdu.R.q + Bpu.c
          + RGEu.C.q + XEu.R.q + RFsu.C.q + XIEu.R.q
          + RNbu.C.q + RN4u.KK.C.q + Rud.q + Riud.q).
  reflexivity.
Qed.
Theorem thma : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
