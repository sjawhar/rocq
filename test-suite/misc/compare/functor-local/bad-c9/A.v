(* C9: thm1 through MU.Inner.q, the permitted sealed parameter of a sealed
   structure in the body of the unsealed functor FU that MU applies. The
   environment's MU.Inner holds that structure, which gives q a body, so
   the walk does not stop there: it reads MU.Inner's implementation and
   reaches the axiom MU.Inner.a, which the config does not permit. *)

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

Theorem thm1 : exists n : nat, n = n.
Proof. exists MU.Inner.q. reflexivity. Qed.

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
