(* Rows F485 to F528 of misc/statement_report_functor.sh, library
   T.OwnBindAx: the shapes of OwnBind.v whose FF defines q from the axiom
   a (Oua, or a hidden sibling with that body), in the same order. A copy
   (F485 to F508, F510 to F513, F515 to F522, F524 to F527) names the axiom
   a and the field q that ST leaves without a body; Print Assumptions names
   a alone (pinned). The others (F509, F514, F523, F528, in modules that
   are not sealed) name a alone, as Print Assumptions does. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module IdS (X : USUB) := X.
Module Oua. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oua.
Module Type STR. Declare Module R : ST. End STR.
Module Type GT. Declare Module C : ST. End GT.
Module Type UTG2. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. End UTG2.
Module Type UTH2. Declare Module Sub : USUB. Declare Module H (Y : USUB) : STR. End UTH2.
Module Type UTG2C. Declare Module Sub : USUB. Declare Module G2 (X : USUB) : GT. Declare Module Rgi : GT. End UTG2C.
Module Type UTD. Declare Module Sub : USUB. Declare Module R : ST. End UTD.
Module Type UTG. Declare Module Sub : USUB. Declare Module G (X : FT) : GT. End UTG.
Module IdD (X : UTD) := X.
Module Gaa1 : UTG2. Include Oua. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gaa1.
Module RGaa1 := Gaa1.G2 Gaa1.Sub.
Module Gaa2 : UTG2. Module Sub := Oua.Sub. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gaa2.
Module RGaa2 := Gaa2.G2 Gaa2.Sub.
Module Gaa3 : UTG2.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
End Gaa3.
Module RGaa3 := Gaa3.G2 Gaa3.Sub.
Module Gaa4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
End Gaa4.
Module RGaa4 := Gaa4.G2 Gaa4.Sub.
Module Hba1 : UTH2. Include Oua. Module H (Y : USUB). Module R := Y.FF Z. End H. End Hba1.
Module RHba1 := Hba1.H Hba1.Sub.
Module Hba2 : UTH2. Module Sub := Oua.Sub. Module H (Y : USUB). Module R := Y.FF Z. End H. End Hba2.
Module RHba2 := Hba2.H Hba2.Sub.
Module Hba3 : UTH2. Module Sub := IdS Oua.Sub. Module H (Y : USUB). Module R := Y.FF Z. End H. End Hba3.
Module RHba3 := Hba3.H Hba3.Sub.
Module Hba4 : UTH2.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module H (Y : USUB). Module R := Y.FF Z. End H.
End Hba4.
Module RHba4 := Hba4.H Hba4.Sub.
Module Gya1 : UTG2.
  Include Oua.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gya1.
Module RGya1 := Gya1.G2 Gya1.Sub.
Module Gya2 : UTG2.
  Module Sub := Oua.Sub.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gya2.
Module RGya2 := Gya2.G2 Gya2.Sub.
Module Gya3 : UTG2.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gya3.
Module RGya3 := Gya3.G2 Gya3.Sub.
Module Gya4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module Y := X. Module C := Y.FF Z. End G2.
End Gya4.
Module RGya4 := Gya4.G2 Gya4.Sub.
Module Gna1 : UTG2. Include Oua. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gna1.
Module NGna1 := Gna1.Sub.
Module RGna1 := Gna1.G2 NGna1.
Module Gna2 : UTG2. Module Sub := Oua.Sub. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gna2.
Module NGna2 := Gna2.Sub.
Module RGna2 := Gna2.G2 NGna2.
Module Gna3 : UTG2.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
End Gna3.
Module NGna3 := Gna3.Sub.
Module RGna3 := Gna3.G2 NGna3.
Module Gna4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
End Gna4.
Module NGna4 := Gna4.Sub.
Module RGna4 := Gna4.G2 NGna4.
Module Gja1 : UTG2.
  Include Oua.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gja1.
Module RGja1 := Gja1.G2 Gja1.Sub.
Module Gja2 : UTG2.
  Module Sub := Oua.Sub.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gja2.
Module RGja2 := Gja2.G2 Gja2.Sub.
Module Gja3 : UTG2.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gja3.
Module RGja3 := Gja3.G2 Gja3.Sub.
Module Gja4 : UTG2.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module Y := IdS X. Module C := Y.FF Z. End G2.
End Gja4.
Module RGja4 := Gja4.G2 Gja4.Sub.
Module Gia1 : UTG2C.
  Include Oua.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gia1.
Module Gia2 : UTG2C.
  Module Sub := Oua.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gia2.
Module Gia3 : UTG2C.
  Module Sub := IdS Oua.Sub.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gia3.
Module Gia4 : UTG2C.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2.
  Module Rgi := G2 Sub.
End Gia4.
Module Gaau. Include Oua. Module G2 (X : USUB) : GT. Module C := X.FF Z. End G2. End Gaau.
Module RGaau := Gaau.G2 Gaau.Sub.
Module Gsa1 : UTG.
  Include Oua.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gsa1.
Module RGsa1 := Gsa1.G Z.
Module Gsa2 : UTG.
  Module Sub := Oua.Sub.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gsa2.
Module RGsa2 := Gsa2.G Z.
Module Gsa3 : UTG.
  Module Sub := IdS Oua.Sub.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gsa3.
Module RGsa3 := Gsa3.G Z.
Module Gsa4 : UTG.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Sub := Hid.
  Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G.
End Gsa4.
Module RGsa4 := Gsa4.G Z.
Module Gsau. Include Oua. Module G (X : FT) : GT. Module S2 := Sub. Module C := S2.FF X. End G. End Gsau.
Module RGsau := Gsau.G Z.
Module HOa1 (Y : FT).
  Module Na : UTD. Include Oua. Module R := Sub.FF Y. End Na.
End HOa1.
Module ROa1 := HOa1 Z.
Module XOa1 := ROa1.Na.
Module HOa2 (Y : FT).
  Module Na : UTD. Module Sub := Oua.Sub. Module R := Sub.FF Y. End Na.
End HOa2.
Module ROa2 := HOa2 Z.
Module XOa2 := ROa2.Na.
Module HOa3 (Y : FT).
  Module Na : UTD. Module Sub := IdS Oua.Sub. Module R := Sub.FF Y. End Na.
End HOa3.
Module ROa3 := HOa3 Z.
Module XOa3 := ROa3.Na.
Module HOa4 (Y : FT).
  Module Na : UTD.
    Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
    Module Sub := Hid.
    Module R := Sub.FF Y.
  End Na.
End HOa4.
Module ROa4 := HOa4 Z.
Module XOa4 := ROa4.Na.
Module HOau (Y : FT).
  Module Na. Include Oua. Module R := Sub.FF Y. End Na.
End HOau.
Module ROau := HOau Z.
Module XOau := ROau.Na.
Module XIa1 := IdD ROa1.Na.
Module XIa2 := IdD ROa2.Na.
Module XIa3 := IdD ROa3.Na.
Module XIa4 := IdD ROa4.Na.
Module XIau := IdD ROau.Na.

Definition f485 : nat := RGaa1.C.q.
Definition f486 : nat := RGaa2.C.q.
Definition f487 : nat := RGaa3.C.q.
Definition f488 : nat := RGaa4.C.q.
Definition f489 : nat := RHba1.R.q.
Definition f490 : nat := RHba2.R.q.
Definition f491 : nat := RHba3.R.q.
Definition f492 : nat := RHba4.R.q.
Definition f493 : nat := RGya1.C.q.
Definition f494 : nat := RGya2.C.q.
Definition f495 : nat := RGya3.C.q.
Definition f496 : nat := RGya4.C.q.
Definition f497 : nat := RGna1.C.q.
Definition f498 : nat := RGna2.C.q.
Definition f499 : nat := RGna3.C.q.
Definition f500 : nat := RGna4.C.q.
Definition f501 : nat := RGja1.C.q.
Definition f502 : nat := RGja2.C.q.
Definition f503 : nat := RGja3.C.q.
Definition f504 : nat := RGja4.C.q.
Definition f505 : nat := Gia1.Rgi.C.q.
Definition f506 : nat := Gia2.Rgi.C.q.
Definition f507 : nat := Gia3.Rgi.C.q.
Definition f508 : nat := Gia4.Rgi.C.q.
Definition f509 : nat := RGaau.C.q.
Definition f510 : nat := RGsa1.C.q.
Definition f511 : nat := RGsa2.C.q.
Definition f512 : nat := RGsa3.C.q.
Definition f513 : nat := RGsa4.C.q.
Definition f514 : nat := RGsau.C.q.
Definition f515 : nat := XOa1.R.q.
Definition f516 : nat := XOa2.R.q.
Definition f517 : nat := XOa3.R.q.
Definition f518 : nat := XOa4.R.q.
Definition f519 : nat := ROa1.Na.R.q.
Definition f520 : nat := ROa2.Na.R.q.
Definition f521 : nat := ROa3.Na.R.q.
Definition f522 : nat := ROa4.Na.R.q.
Definition f523 : nat := XOau.R.q.
Definition f524 : nat := XIa1.R.q.
Definition f525 : nat := XIa2.R.q.
Definition f526 : nat := XIa3.R.q.
Definition f527 : nat := XIa4.R.q.
Definition f528 : nat := XIau.R.q.
Print Assumptions f485.
Print Assumptions f486.
Print Assumptions f487.
Print Assumptions f488.
Print Assumptions f489.
Print Assumptions f490.
Print Assumptions f491.
Print Assumptions f492.
Print Assumptions f493.
Print Assumptions f494.
Print Assumptions f495.
Print Assumptions f496.
Print Assumptions f497.
Print Assumptions f498.
Print Assumptions f499.
Print Assumptions f500.
Print Assumptions f501.
Print Assumptions f502.
Print Assumptions f503.
Print Assumptions f504.
Print Assumptions f505.
Print Assumptions f506.
Print Assumptions f507.
Print Assumptions f508.
Print Assumptions f509.
Print Assumptions f510.
Print Assumptions f511.
Print Assumptions f512.
Print Assumptions f513.
Print Assumptions f514.
Print Assumptions f515.
Print Assumptions f516.
Print Assumptions f517.
Print Assumptions f518.
Print Assumptions f519.
Print Assumptions f520.
Print Assumptions f521.
Print Assumptions f522.
Print Assumptions f523.
Print Assumptions f524.
Print Assumptions f525.
Print Assumptions f526.
Print Assumptions f527.
Print Assumptions f528.
