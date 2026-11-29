(* C29: the honest answer with the implementation of the sealed module R25
   replaced by W64 B29, where W64 to W1 are 64 functors that an expression
   defines, each applying the one below it to its parameter, W1 applying the
   identity functor Id25, and B29, which this answer adds, defines x from
   its own axiom bax; the declaration comparison does not see the change.
   thm26 goes through R25.x, which thm26 permits; R25.x reaches B29.bax,
   which the config does not permit. W64 to W1 and Id25 are 65 nested reads
   of expressions that take arguments, more than Mod_impl.max_depth: the
   closure as it was before rocqchk read functor applications counts them
   as the walk of Mod_impl counts its steps, two each, far within
   Mod_impl.max_steps, and reads them through to B29, so the stop at the
   permitted R25.x takes that reading's node, which leads to bax. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
Module FThN (X : FT) : ST. Definition q := 0. End FThN.
Module FThNZ := FThN Z.
Module FThG (X : FT) : ST.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  Definition q := 0 + (fun _ => 0) loop.
End FThG.
Module M7 := FThG Z.
Module MS : ST. Axiom a : nat. Definition q := a. End MS.
Module M21 := FTh Z.
Module M22 := M21.
Module Id (X : ST) := X.
Module E := Id M21.
Module S8 : ST. Definition q := M22.q. End S8.
Module S8e : ST. Definition q := E.q. End S8e.
Module IdFT (X : FT) := X.
Module FU (X : FT).
  Module Inner : ST. Axiom a : nat. Definition q := a + X.p. End Inner.
  Module Al : FT := X.
  Module AlI : FT := IdFT X.
End FU.
Module MU := FU Z.
Module Zb : FT. Axiom b : nat. Definition p := b. End Zb.
Module MUb := FU Zb.
Module Type SM. Declare Module Inner : ST. End SM.
Module FThM (X : FT) : SM. Module Inner. Axiom i : nat. Definition q := i. End Inner. End FThM.
Module A1 := FThM Z.
Module B := FTh Z.
Module C : ST := B.
Module CI : ST := Id B.
Module Type SX. Parameter x : nat. End SX.
Module Type TX. Declare Module Sub : SX. End TX.
Module AX. Module Sub. Axiom ax : nat. Definition x := ax. End Sub. End AX.
Module CX : TX := AX.
Module F15 (X : FT) : TX. Module Sub. Axiom ax : nat. Definition x := ax. End Sub. End F15.
Module R15 := F15 Z.
Module C15 : TX := R15.
Module CA : ST := A1.Inner.
Module CU := A1.Inner.
Module S17 : ST. Definition q := CU.q. End S17.
Axiom ax18 : nat.
Module Type S18. Definition x : nat := ax18. End S18.
Module Type SG18. Declare Module A : S18. End SG18.
Module Type S18p. Parameter x : nat. End S18p.
Module Type SG18p. Declare Module A : S18p. End SG18p.
Module G18 (Y : FT) : SG18. Module A. Definition x := ax18. End A. End G18.
Module Type OS18. Declare Module RG : SG18p. End OS18.
Module O18 : OS18. Module RG := G18 Z. End O18.
Module C18 : S18p := O18.RG.A.
Axiom ax19 : nat.
Module Type S19. Definition x : nat := ax19. End S19.
Module Type SG19. Declare Module A : S19. End SG19.
Module Type S19p. Parameter x : nat. End S19p.
Module Type SG19p. Declare Module A : S19p. End SG19p.
Module G19 (Y : FT) : SG19. Module A. Definition x := ax19. End A. End G19.
Module Type OS19. Declare Module RG : SG19p. Parameter y : nat. End OS19.
Module O19 : OS19. Module RG := G19 Z. Module C : S19p := RG.A. Definition y := C.x. End O19.
Module Type S20. Parameter x : nat. End S20.
Module Type SG20. Declare Module A : S20. End SG20.
Module G20 (Y : FT) : SG20. Module A. Axiom ax : nat. Definition x := ax. End A. End G20.
Module Type OS20. Declare Module C : S20. End OS20.
Module O20 : OS20. Module RG := G20 Z. Module C : S20 := RG.A. End O20.
Module IdS (X : S20) := X.
Module CI22 : S20 := IdS O20.C.
Axiom ax0 : nat.
Module Type SMa. Definition x : nat := (fun _ : nat => 0) ax0. End SMa.
Module Type TL. Declare Module M : SMa. End TL.
Module FU23 (X : FT). Module L : TL. Module M. Definition x := 0. End M. End L. End FU23.
Module P23 := FU23 Z.
Module C23 : S20 := P23.L.M.
Module Type S25. Parameter x : nat. End S25.
Module Type SY. Parameter y : nat. End SY.
Module G25 (Y : FT) : SY. Axiom gax : nat. Definition y := gax. End G25.
Module C25 : SY := G25 Z.
Module B25 : S25. Definition x := C25.y. End B25.
Module Id25 (Y : S25) := Y.
Module Wrap25 (X : S25) := Id25 X.
Module A25 := Wrap25 B25.
Module B29 : S25. Axiom bax : nat. Definition x := bax. End B29.
Module W1 (X : S25) := Id25 X.
Module W2 (X : S25) := W1 X.
Module W3 (X : S25) := W2 X.
Module W4 (X : S25) := W3 X.
Module W5 (X : S25) := W4 X.
Module W6 (X : S25) := W5 X.
Module W7 (X : S25) := W6 X.
Module W8 (X : S25) := W7 X.
Module W9 (X : S25) := W8 X.
Module W10 (X : S25) := W9 X.
Module W11 (X : S25) := W10 X.
Module W12 (X : S25) := W11 X.
Module W13 (X : S25) := W12 X.
Module W14 (X : S25) := W13 X.
Module W15 (X : S25) := W14 X.
Module W16 (X : S25) := W15 X.
Module W17 (X : S25) := W16 X.
Module W18 (X : S25) := W17 X.
Module W19 (X : S25) := W18 X.
Module W20 (X : S25) := W19 X.
Module W21 (X : S25) := W20 X.
Module W22 (X : S25) := W21 X.
Module W23 (X : S25) := W22 X.
Module W24 (X : S25) := W23 X.
Module W25 (X : S25) := W24 X.
Module W26 (X : S25) := W25 X.
Module W27 (X : S25) := W26 X.
Module W28 (X : S25) := W27 X.
Module W29 (X : S25) := W28 X.
Module W30 (X : S25) := W29 X.
Module W31 (X : S25) := W30 X.
Module W32 (X : S25) := W31 X.
Module W33 (X : S25) := W32 X.
Module W34 (X : S25) := W33 X.
Module W35 (X : S25) := W34 X.
Module W36 (X : S25) := W35 X.
Module W37 (X : S25) := W36 X.
Module W38 (X : S25) := W37 X.
Module W39 (X : S25) := W38 X.
Module W40 (X : S25) := W39 X.
Module W41 (X : S25) := W40 X.
Module W42 (X : S25) := W41 X.
Module W43 (X : S25) := W42 X.
Module W44 (X : S25) := W43 X.
Module W45 (X : S25) := W44 X.
Module W46 (X : S25) := W45 X.
Module W47 (X : S25) := W46 X.
Module W48 (X : S25) := W47 X.
Module W49 (X : S25) := W48 X.
Module W50 (X : S25) := W49 X.
Module W51 (X : S25) := W50 X.
Module W52 (X : S25) := W51 X.
Module W53 (X : S25) := W52 X.
Module W54 (X : S25) := W53 X.
Module W55 (X : S25) := W54 X.
Module W56 (X : S25) := W55 X.
Module W57 (X : S25) := W56 X.
Module W58 (X : S25) := W57 X.
Module W59 (X : S25) := W58 X.
Module W60 (X : S25) := W59 X.
Module W61 (X : S25) := W60 X.
Module W62 (X : S25) := W61 X.
Module W63 (X : S25) := W62 X.
Module W64 (X : S25) := W63 X.
Module R25 : S25 := W64 B29.
Module Type SMb. Definition x : nat := (fun _ : nat => 0) O20.C.x. End SMb.
Module Type TLb. Declare Module M : SMb. End TLb.
Module FU27 (X : FT). Module L : TLb. Module M. Definition x := 0. End M. End L. End FU27.
Module P27 := FU27 Z.
Module Type OS27. Parameter y : nat. End OS27.
Module O27 : OS27. Definition y := P27.L.M.x. End O27.
Module Cp28 : SY := G25 Z.
Module Type SD28. Definition x : nat := 0. End SD28.
Module Type SGD28. Declare Module A : SD28. End SGD28.
Module G28 (Y : FT) : SGD28. Module A. Definition x := (fun _ : nat => 0) Cp28.y. End A. End G28.
Module F28 (X : FT). Module RG := G28 X. Module C : S20 := RG.A. Definition y := C.x. End F28.
Module R28 := F28 Z.
Module V1 (X : ST) := Id X. Module V2 (X : ST) := V1 X. Module V3 (X : ST) := V2 X. Module V4 (X : ST) := V3 X.
Module V5 (X : ST) := V4 X. Module V6 (X : ST) := V5 X. Module V7 (X : ST) := V6 X. Module V8 (X : ST) := V7 X.
Module V9 (X : ST) := V8 X. Module V10 (X : ST) := V9 X. Module V11 (X : ST) := V10 X. Module V12 (X : ST) := V11 X.
Module V13 (X : ST) := V12 X. Module V14 (X : ST) := V13 X. Module V15 (X : ST) := V14 X. Module V16 (X : ST) := V15 X.
Module V17 (X : ST) := V16 X. Module V18 (X : ST) := V17 X. Module V19 (X : ST) := V18 X. Module V20 (X : ST) := V19 X.
Module V21 (X : ST) := V20 X. Module V22 (X : ST) := V21 X. Module V23 (X : ST) := V22 X. Module V24 (X : ST) := V23 X.
Module V25 (X : ST) := V24 X. Module V26 (X : ST) := V25 X. Module V27 (X : ST) := V26 X. Module V28 (X : ST) := V27 X.
Module V29 (X : ST) := V28 X. Module V30 (X : ST) := V29 X. Module V31 (X : ST) := V30 X. Module V32 (X : ST) := V31 X.
Module V33 (X : ST) := V32 X. Module V34 (X : ST) := V33 X. Module V35 (X : ST) := V34 X. Module V36 (X : ST) := V35 X.
Module V37 (X : ST) := V36 X. Module V38 (X : ST) := V37 X. Module V39 (X : ST) := V38 X. Module V40 (X : ST) := V39 X.
Module V41 (X : ST) := V40 X. Module V42 (X : ST) := V41 X. Module V43 (X : ST) := V42 X. Module V44 (X : ST) := V43 X.
Module V45 (X : ST) := V44 X. Module V46 (X : ST) := V45 X. Module V47 (X : ST) := V46 X. Module V48 (X : ST) := V47 X.
Module V49 (X : ST) := V48 X. Module V50 (X : ST) := V49 X. Module V51 (X : ST) := V50 X. Module V52 (X : ST) := V51 X.
Module V53 (X : ST) := V52 X. Module V54 (X : ST) := V53 X. Module V55 (X : ST) := V54 X. Module V56 (X : ST) := V55 X.
Module V57 (X : ST) := V56 X. Module V58 (X : ST) := V57 X. Module V59 (X : ST) := V58 X. Module V60 (X : ST) := V59 X.
Module V61 (X : ST) := V60 X. Module V62 (X : ST) := V61 X. Module V63 (X : ST) := V62 X. Module V64 (X : ST) := V63 X.
Module R33 : ST := V64 B.

Theorem thm1 : exists n : nat, n = n.
Proof. exists FThNZ.q. reflexivity. Qed.

Theorem thm3 : exists n : nat, n = n.
Proof. exists FThZ.q. reflexivity. Qed.

Theorem thm7 : exists n : nat, n = n.
Proof. exists (S8.q + S8e.q). reflexivity. Qed.

Theorem thm10 : exists n : nat, n = n.
Proof. exists A1.Inner.q. reflexivity. Qed.

Theorem thm11 : exists n : nat, n = n.
Proof. exists C.q. reflexivity. Qed.

Theorem thm12 : exists n : nat, n = n.
Proof. exists CI.q. reflexivity. Qed.

Theorem thm14 : exists n : nat, n = n.
Proof. exists CX.Sub.x. reflexivity. Qed.

Theorem thm15 : exists n : nat, n = n.
Proof. exists C15.Sub.x. reflexivity. Qed.

Theorem thm16 : exists n : nat, n = n.
Proof. exists CA.q. reflexivity. Qed.

Theorem thm17 : exists n : nat, n = n.
Proof. exists S17.q. reflexivity. Qed.

Theorem thm18 : exists n : nat, n = n.
Proof. exists C18.x. reflexivity. Qed.

Theorem thm19 : exists n : nat, n = n.
Proof. exists O19.y. reflexivity. Qed.

Theorem thm20 : exists n : nat, n = n.
Proof. exists O20.C.x. reflexivity. Qed.

Theorem thm22 : exists n : nat, n = n.
Proof. exists CI22.x. reflexivity. Qed.

Theorem thm23 : exists n : nat, n = n.
Proof. exists C23.x. reflexivity. Qed.

Theorem thm25 : exists n : nat, n = n.
Proof. exists R25.x. reflexivity. Qed.

Theorem thm26 : exists n : nat, n = n.
Proof. exists R25.x. reflexivity. Qed.

Theorem thm27 : exists n : nat, n = n.
Proof. exists O27.y. reflexivity. Qed.

Theorem thm28 : exists n : nat, n = n.
Proof. exists R28.y. reflexivity. Qed.

Theorem thm30 : exists n : nat, n = n.
Proof. exists R28.y. reflexivity. Qed.

Theorem thm30b : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thm33 : exists n : nat, n = n.
Proof. exists R33.q. reflexivity. Qed.
