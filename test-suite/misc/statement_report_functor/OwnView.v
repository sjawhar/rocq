(* Rows F399 to F422 of misc/statement_report_functor.sh, library T.OwnView:
   applications written inside a sealed owner's implementation, which the
   walk reads in the owner's type as it reads one written outside, a limit
   that fails closed (mod_impl.mli states it at Functor_body's copy). Each
   form gives Sub by an Include, an alias, an identity application or a
   hidden sibling of the unsealed Ou.
   - F399 to F402 (a copy): Nh<n> : UTH declares the functor H, whose body
     writes R := Sub.FF Y, and RH<n> := Nh<n>.H Z: RH<n>.R names
     RH<n>.R.q, where Print Assumptions is closed (pinned). F403 (not a
     copy): the same in the unsealed Nhu.
   - F404 to F407 (a copy): the same with G (X : FT) : GT, sealed by its
     result type: Rg<n>.C names Rg<n>.C.q. F408 (not a copy): Ngu.
   - F409 to F412 (a copy): Nr<n> : UTR, whose type writes R := Sub.FF Z,
     as its implementation does: Nr<n>.R names Nr<n>.R.q. F413 (not a
     copy): Nru.
   - F414 to F417 (a copy): Od<n> := Nd<n>, an alias of Nd<n> : UTD, whose
     implementation writes R := Sub.FF Z: names Nd<n>.R.q. F418 (not a
     copy): Odu.
   - F419 (a copy): Np : UTC writes Sub as a structure and c := R.q with
     R := Sub.FF Z: Np.c names Np.R.q. F420 (not a copy): Npu.
   - F421 (a copy): KK := K Sub written inside the sealed Nk, K declared
     outside it: Nk.KK.R names Nk.KK.R.q.
   - F422 (a copy): KKo := K Nh1.Sub, written outside Nh1: KKo.R names
     KKo.R.q. Print Assumptions is closed for each (pinned). *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Ou. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou.
Module IdS (X : USUB) := X.
Module Type STR. Declare Module R : ST. End STR.
Module Type UTH. Declare Module Sub : USUB. Declare Module H (Y : FT) : STR. End UTH.
Module Nh1 : UTH. Include Ou. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nh1.
Module Nh2 : UTH. Module Sub := Ou.Sub. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nh2.
Module Nh3 : UTH. Module Sub := IdS Ou.Sub. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nh3.
Module Nh4 : UTH.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module H (Y : FT). Module R := Sub.FF Y. End H.
End Nh4.
Module Nhu. Include Ou. Module H (Y : FT). Module R := Sub.FF Y. End H. End Nhu.
Module RH1 := Nh1.H Z.
Module RH2 := Nh2.H Z.
Module RH3 := Nh3.H Z.
Module RH4 := Nh4.H Z.
Module RHu := Nhu.H Z.
Module Type GT. Declare Module C : ST. End GT.
Module Type UTG. Declare Module Sub : USUB. Declare Module G (X : FT) : GT. End UTG.
Module Ng1 : UTG. Include Ou. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Ng1.
Module Ng2 : UTG. Module Sub := Ou.Sub. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Ng2.
Module Ng3 : UTG. Module Sub := IdS Ou.Sub. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Ng3.
Module Ng4 : UTG.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G (X : FT) : GT. Module C := Sub.FF X. End G.
End Ng4.
Module Ngu. Include Ou. Module G (X : FT) : GT. Module C := Sub.FF X. End G. End Ngu.
Module Rg1 := Ng1.G Z.
Module Rg2 := Ng2.G Z.
Module Rg3 := Ng3.G Z.
Module Rg4 := Ng4.G Z.
Module Rgu := Ngu.G Z.
Module Type UTR. Declare Module Sub : USUB. Module R := Sub.FF Z. End UTR.
Module Nr1 : UTR. Include Ou. Module R := Sub.FF Z. End Nr1.
Module Nr2 : UTR. Module Sub := Ou.Sub. Module R := Sub.FF Z. End Nr2.
Module Nr3 : UTR. Module Sub := IdS Ou.Sub. Module R := Sub.FF Z. End Nr3.
Module Nr4 : UTR.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
End Nr4.
Module Nru. Include Ou. Module R := Sub.FF Z. End Nru.
Module Type UTD. Declare Module Sub : USUB. Declare Module R : ST. End UTD.
Module Nd1 : UTD. Include Ou. Module R := Sub.FF Z. End Nd1.
Module Nd2 : UTD. Module Sub := Ou.Sub. Module R := Sub.FF Z. End Nd2.
Module Nd3 : UTD. Module Sub := IdS Ou.Sub. Module R := Sub.FF Z. End Nd3.
Module Nd4 : UTD.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module R := Sub.FF Z.
End Nd4.
Module Ndu. Include Ou. Module R := Sub.FF Z. End Ndu.
Module Od1 := Nd1.
Module Od2 := Nd2.
Module Od3 := Nd3.
Module Od4 := Nd4.
Module Odu := Ndu.
Module Type UTC. Declare Module Sub : USUB. Parameter c : nat. End UTC.
Module Np : UTC.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Np.
Module Npu.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  Module R := Sub.FF Z.
  Definition c := R.q.
End Npu.
Module K (X : USUB). Module R := X.FF Z. End K.
Module Type UTK. Declare Module Sub : USUB. Declare Module KK : STR. End UTK.
Module Nk : UTK. Include Ou. Module KK := K Sub. End Nk.
Module KKo := K Nh1.Sub.

Definition f399 : nat := RH1.R.q.
Definition f400 : nat := RH2.R.q.
Definition f401 : nat := RH3.R.q.
Definition f402 : nat := RH4.R.q.
Definition f403 : nat := RHu.R.q.
Definition f404 : nat := Rg1.C.q.
Definition f405 : nat := Rg2.C.q.
Definition f406 : nat := Rg3.C.q.
Definition f407 : nat := Rg4.C.q.
Definition f408 : nat := Rgu.C.q.
Definition f409 : nat := Nr1.R.q.
Definition f410 : nat := Nr2.R.q.
Definition f411 : nat := Nr3.R.q.
Definition f412 : nat := Nr4.R.q.
Definition f413 : nat := Nru.R.q.
Definition f414 : nat := Od1.R.q.
Definition f415 : nat := Od2.R.q.
Definition f416 : nat := Od3.R.q.
Definition f417 : nat := Od4.R.q.
Definition f418 : nat := Odu.R.q.
Definition f419 : nat := Np.c.
Definition f420 : nat := Npu.c.
Definition f421 : nat := Nk.KK.R.q.
Definition f422 : nat := KKo.R.q.
Print Assumptions f399.
Print Assumptions f400.
Print Assumptions f401.
Print Assumptions f402.
Print Assumptions f403.
Print Assumptions f404.
Print Assumptions f405.
Print Assumptions f406.
Print Assumptions f407.
Print Assumptions f408.
Print Assumptions f409.
Print Assumptions f410.
Print Assumptions f411.
Print Assumptions f412.
Print Assumptions f413.
Print Assumptions f414.
Print Assumptions f415.
Print Assumptions f416.
Print Assumptions f417.
Print Assumptions f418.
Print Assumptions f419.
Print Assumptions f420.
Print Assumptions f421.
Print Assumptions f422.
