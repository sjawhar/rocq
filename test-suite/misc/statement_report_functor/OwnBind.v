(* Rows F441 to F484 of misc/statement_report_functor.sh, library T.OwnBind:
   a functor that a sealed owner declares, applied outside the owner to the
   owner's own Sub, and an owner declared inside a functor body
   (mod_impl.mli states the rule at Functor_body's copy). Each form gives
   Sub by an Include, an alias, an identity application or a hidden
   sibling of the unsealed Ou (1 to 4).
   - F441 to F444 (a copy): Ga<n> : UTG2 declares G2 (X : USUB) : GT,
     whose body writes C := X.FF Z, and RGa<n> := Ga<n>.G2 Ga<n>.Sub: the
     walk reads Ga<n>.Sub in UTG2, so RGa<n>.C names the field RGa<n>.C.q
     that ST leaves without a body; Print Assumptions is closed (pinned).
   - F445 to F448 (a copy): the same with Hb<n> : UTH2, whose
     H (Y : USUB) is not sealed by its result type: RHb<n> := Hb<n>.H
     Hb<n>.Sub names RHb<n>.R.q.
   - F449 to F452 (a copy): G2's body aliases its parameter,
     Module Y := X. Module C := Y.FF Z.: RGy<n>.C names RGy<n>.C.q.
   - F453 to F456 (a copy): the argument is an alias of the owner's Sub,
     NGn<n> := Gn<n>.Sub: RGn<n>.C names RGn<n>.C.q.
   - F457 to F460 (a copy): G2's body applies an identity functor to its
     parameter, Module Y := IdS X. Module C := Y.FF Z.: RGj<n>.C names
     RGj<n>.C.q.
   - F461 to F484: the walk reads Sub in the owner's type also for an
     application written inside the owner's implementation, a limit that
     fails closed, so these are copies too and name the field q (Print
     Assumptions closed, pinned):
     Rgi := G2 Sub written inside Gi<n> : UTG2C (F461 to F464); a body of
     G declared in Gs<n> : UTG that reaches Sub through S2 := Sub, applied
     outside as RGs<n> := Gs<n>.G Z (F466 to F469); and R := Sub.FF Y
     written inside Na : UTD declared by the functor HO<n>, read through
     XO<n> := RO<n>.Na (F471 to F474), directly as RO<n>.Na.R (F475 to
     F478) or through XI<n> := IdD RO<n>.Na (F480 to F483). In a module that
     is not sealed (F465 Gau, F470 Gsu, F479 and F484 an unsealed Na) none
     is a copy. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module IdS (X : USUB) := X.
Module Ou. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou.
Module Type STR. Declare Module R : ST. End STR.
Module Type GT. Declare Module C : ST. End GT.
Module Type UTG2. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. End UTG2.
Module Type UTH2. Declare Module Sub : USUB. Declare Module H (Y : USUB) : STR. End UTH2.
Module Type UTG2C. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. Declare Module Rgi : GT. End UTG2C.
Module Type UTD. Declare Module Sub : USUB. Declare Module R : ST. End UTD.
Module Type UTG. Declare Module Sub : USUB. Declare Module G (X : FT) : GT. End UTG.
Module IdD (X : UTD) := X.
Module Ga1 : UTG2. Include Ou. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Ga1.
Module RGa1 := Ga1.G2 Ga1.Sub.
Module Ga2 : UTG2. Module Sub := Ou.Sub. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Ga2.
Module RGa2 := Ga2.G2 Ga2.Sub.
Module Ga3 : UTG2. Module Sub := IdS Ou.Sub. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Ga3.
Module RGa3 := Ga3.G2 Ga3.Sub.
Module Ga4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
End Ga4.
Module RGa4 := Ga4.G2 Ga4.Sub.
Module Hb1 : UTH2. Include Ou. Module H (Y : USUB). Module R := Y.FF Z. End H. End Hb1.
Module RHb1 := Hb1.H Hb1.Sub.
Module Hb2 : UTH2. Module Sub := Ou.Sub. Module H (Y : USUB). Module R := Y.FF Z. End H. End Hb2.
Module RHb2 := Hb2.H Hb2.Sub.
Module Hb3 : UTH2. Module Sub := IdS Ou.Sub. Module H (Y : USUB). Module R := Y.FF Z. End H. End Hb3.
Module RHb3 := Hb3.H Hb3.Sub.
Module Hb4 : UTH2.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module H (Y : USUB). Module R := Y.FF Z. End H.
End Hb4.
Module RHb4 := Hb4.H Hb4.Sub.
Module Gy1 : UTG2. Include Ou. Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2. End Gy1.
Module RGy1 := Gy1.G2 Gy1.Sub.
Module Gy2 : UTG2.
  Module Sub := Ou.Sub.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gy2.
Module RGy2 := Gy2.G2 Gy2.Sub.
Module Gy3 : UTG2.
  Module Sub := IdS Ou.Sub.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gy3.
Module RGy3 := Gy3.G2 Gy3.Sub.
Module Gy4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gy4.
Module RGy4 := Gy4.G2 Gy4.Sub.
Module Gn1 : UTG2. Include Ou. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gn1.
Module NGn1 := Gn1.Sub.
Module RGn1 := Gn1.G2 NGn1.
Module Gn2 : UTG2. Module Sub := Ou.Sub. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gn2.
Module NGn2 := Gn2.Sub.
Module RGn2 := Gn2.G2 NGn2.
Module Gn3 : UTG2. Module Sub := IdS Ou.Sub. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gn3.
Module NGn3 := Gn3.Sub.
Module RGn3 := Gn3.G2 NGn3.
Module Gn4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
End Gn4.
Module NGn4 := Gn4.Sub.
Module RGn4 := Gn4.G2 NGn4.
Module Gj1 : UTG2.
  Include Ou.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gj1.
Module RGj1 := Gj1.G2 Gj1.Sub.
Module Gj2 : UTG2.
  Module Sub := Ou.Sub.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gj2.
Module RGj2 := Gj2.G2 Gj2.Sub.
Module Gj3 : UTG2.
  Module Sub := IdS Ou.Sub.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gj3.
Module RGj3 := Gj3.G2 Gj3.Sub.
Module Gj4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gj4.
Module RGj4 := Gj4.G2 Gj4.Sub.
Module Gi1 : UTG2C.
  Include Ou.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gi1.
Module Gi2 : UTG2C.
  Module Sub := Ou.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gi2.
Module Gi3 : UTG2C.
  Module Sub := IdS Ou.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gi3.
Module Gi4 : UTG2C.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gi4.
Module Gau. Include Ou. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gau.
Module RGau := Gau.G2 Gau.Sub.
Module Gs1 : UTG. Include Ou. Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G. End Gs1.
Module RGs1 := Gs1.G Z.
Module Gs2 : UTG.
  Module Sub := Ou.Sub.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gs2.
Module RGs2 := Gs2.G Z.
Module Gs3 : UTG.
  Module Sub := IdS Ou.Sub.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gs3.
Module RGs3 := Gs3.G Z.
Module Gs4 : UTG.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gs4.
Module RGs4 := Gs4.G Z.
Module Gsu. Include Ou. Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G. End Gsu.
Module RGsu := Gsu.G Z.
Module HO1 (Y : FT).
  Module Na : UTD. Include Ou. Module R := Sub.FF Y. End Na.
End HO1.
Module RO1 := HO1 Z.
Module XO1 := RO1.Na.
Module HO2 (Y : FT).
  Module Na : UTD. Module Sub := Ou.Sub. Module R := Sub.FF Y. End Na.
End HO2.
Module RO2 := HO2 Z.
Module XO2 := RO2.Na.
Module HO3 (Y : FT).
  Module Na : UTD. Module Sub := IdS Ou.Sub. Module R := Sub.FF Y. End Na.
End HO3.
Module RO3 := HO3 Z.
Module XO3 := RO3.Na.
Module HO4 (Y : FT).
  Module Na : UTD.
    Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
    Module Sub := Hid.
    Module R := Sub.FF Y.
  End Na.
End HO4.
Module RO4 := HO4 Z.
Module XO4 := RO4.Na.
Module HOu (Y : FT).
  Module Na. Include Ou. Module R := Sub.FF Y. End Na.
End HOu.
Module ROu := HOu Z.
Module XOu := ROu.Na.
Module XI1 := IdD RO1.Na.
Module XI2 := IdD RO2.Na.
Module XI3 := IdD RO3.Na.
Module XI4 := IdD RO4.Na.
Module XIu := IdD ROu.Na.

Definition f441 : nat := RGa1.C.q.
Definition f442 : nat := RGa2.C.q.
Definition f443 : nat := RGa3.C.q.
Definition f444 : nat := RGa4.C.q.
Definition f445 : nat := RHb1.R.q.
Definition f446 : nat := RHb2.R.q.
Definition f447 : nat := RHb3.R.q.
Definition f448 : nat := RHb4.R.q.
Definition f449 : nat := RGy1.C.q.
Definition f450 : nat := RGy2.C.q.
Definition f451 : nat := RGy3.C.q.
Definition f452 : nat := RGy4.C.q.
Definition f453 : nat := RGn1.C.q.
Definition f454 : nat := RGn2.C.q.
Definition f455 : nat := RGn3.C.q.
Definition f456 : nat := RGn4.C.q.
Definition f457 : nat := RGj1.C.q.
Definition f458 : nat := RGj2.C.q.
Definition f459 : nat := RGj3.C.q.
Definition f460 : nat := RGj4.C.q.
Definition f461 : nat := Gi1.Rgi.C.q.
Definition f462 : nat := Gi2.Rgi.C.q.
Definition f463 : nat := Gi3.Rgi.C.q.
Definition f464 : nat := Gi4.Rgi.C.q.
Definition f465 : nat := RGau.C.q.
Definition f466 : nat := RGs1.C.q.
Definition f467 : nat := RGs2.C.q.
Definition f468 : nat := RGs3.C.q.
Definition f469 : nat := RGs4.C.q.
Definition f470 : nat := RGsu.C.q.
Definition f471 : nat := XO1.R.q.
Definition f472 : nat := XO2.R.q.
Definition f473 : nat := XO3.R.q.
Definition f474 : nat := XO4.R.q.
Definition f475 : nat := RO1.Na.R.q.
Definition f476 : nat := RO2.Na.R.q.
Definition f477 : nat := RO3.Na.R.q.
Definition f478 : nat := RO4.Na.R.q.
Definition f479 : nat := XOu.R.q.
Definition f480 : nat := XI1.R.q.
Definition f481 : nat := XI2.R.q.
Definition f482 : nat := XI3.R.q.
Definition f483 : nat := XI4.R.q.
Definition f484 : nat := XIu.R.q.
Print Assumptions f441.
Print Assumptions f442.
Print Assumptions f443.
Print Assumptions f444.
Print Assumptions f445.
Print Assumptions f446.
Print Assumptions f447.
Print Assumptions f448.
Print Assumptions f449.
Print Assumptions f450.
Print Assumptions f451.
Print Assumptions f452.
Print Assumptions f453.
Print Assumptions f454.
Print Assumptions f455.
Print Assumptions f456.
Print Assumptions f457.
Print Assumptions f458.
Print Assumptions f459.
Print Assumptions f460.
Print Assumptions f461.
Print Assumptions f462.
Print Assumptions f463.
Print Assumptions f464.
Print Assumptions f465.
Print Assumptions f466.
Print Assumptions f467.
Print Assumptions f468.
Print Assumptions f469.
Print Assumptions f470.
Print Assumptions f471.
Print Assumptions f472.
Print Assumptions f473.
Print Assumptions f474.
Print Assumptions f475.
Print Assumptions f476.
Print Assumptions f477.
Print Assumptions f478.
Print Assumptions f479.
Print Assumptions f480.
Print Assumptions f481.
Print Assumptions f482.
Print Assumptions f483.
Print Assumptions f484.
