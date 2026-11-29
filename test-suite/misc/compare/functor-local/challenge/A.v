(* Rows C1, C3, C5 to C18, C9b and C9c of misc/statement_report_functor.sh (the
   spec's -compare rows): sealed functor applications declared in a
   challenge file. FThZ applies FTh, whose body declares the axiom a; FThNZ
   applies FThN, whose body has no axiom; M7 applies FThG, whose body holds
   a fixpoint with its guard check bypassed; MS is a plain sealed module, no
   application, whose implementation declares the axiom a; M22 is an alias
   of the application M21, and E applies the identity functor Id to it; S8
   and S8e are plain sealed modules whose implementations read M22.q and
   E.q. MU and MUb apply the unsealed FU, whose body declares a sealed
   structure Inner with the axiom a, so the environment's MU.Inner holds
   that implementation, a sealed alias Al of its parameter and a sealed
   identity application AlI of it, Zb for MUb, whose implementation
   declares the axiom b; A1 applies FThM, sealed by SM,
   which declares Inner with Declare Module, so the environment's A1.Inner
   holds no implementation. C is a sealed alias of the application B, and
   CI a sealed identity application of it; CX is a sealed alias of AX, a
   structure whose submodule Sub declares the axiom ax. C15 is a sealed
   alias of the application R15, whose functor body declares Sub with the
   axiom ax, and whose type, TX, declares Sub with Declare Module; CA is a
   sealed alias of A1.Inner, CU an unsealed one, and S17 a plain sealed
   module whose implementation reads CU.q. C18 is a sealed alias of the
   module A of the application RG in the sealed module O18, whose type
   declares RG with SG18p, where A's x is a parameter; RG's own type, SG18,
   defines x as the axiom ax18. The config permits Top.A.FThZ.q,
   Top.A.MS.q, Top.A.M21.q, Top.A.FThZ2.q, which the challenge does not
   declare, Top.A.MU.Inner.q, Top.A.A1.Inner.q, Top.A.MUb.Al.p,
   Top.A.MUb.AlI.p, Top.A.C.q, Top.A.CI.q, Top.A.CX.Sub.x,
   Top.A.C15.Sub.x and Top.A.O18.RG.A.x, and thm14 alone Top.A.CX.Sub.x
   and Top.A.AX.Sub.ax. *)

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
Proof.
Admitted.

Theorem thm3 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm7 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm10 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm11 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm12 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm14 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm15 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm16 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm17 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm18 : exists n : nat, n = n.
Proof.
Admitted.
