(* Rows F1 to F23 and U3 of misc/statement_report_functor.sh: the module
   shapes of dispatch://BET-1404/artifact/bet1404-shapes-v (version 2), one
   statement per row, in the library T.Rep. The test compiles this file
   with coqc -Q <dir> T, reads the output of each Print Assumptions below,
   and runs rocqchk -statement-report on the same statements. Each comment
   names the row of the spec's tables that the statements under it hold. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Zb : FT. Axiom b : nat. Definition p := b. End Zb.

(* F1: axiom in functor body *)
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
Definition f1 := FThZ.q.
Print Assumptions f1.

(* F2: no axiom *)
Module FThN (X : FT) : ST. Definition q := 0. End FThN.
Module FThNZ := FThN Z.
Definition f2 := FThNZ.q.
Print Assumptions f2.

(* F3: opaque *)
Module FThO (X : FT) : ST. Lemma q : nat. Proof. exact 0. Qed. End FThO.
Module FThOZ := FThO Z.
Definition f3 := FThOZ.q.
Print Assumptions f3.

(* F4/F5: uses argument *)
Module FThX (X : FT) : ST. Definition q := X.p. End FThX.
Module M4 := FThX Z.
Definition f4 := M4.q.
Print Assumptions f4.
Module M5 := FThX Zb.
Definition f5 := M5.q.
Print Assumptions f5.

(* F6: Declare Module at top level *)
Declare Module Zd : FT.
Module M6 := FThX Zd.
Definition f6 := M6.q.
Print Assumptions f6.

(* F7: unsafe fixpoint in functor body *)
Module FThG (X : FT) : ST.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  Definition q := 0 + (fun _ => 0) loop.
End FThG.
Module M7 := FThG Z.
Definition f7 := M7.q.
Print Assumptions f7.

(* F8: sealing at application *)
Module FTr (X : FT). Axiom a : nat. Definition q := a. End FTr.
Module M8 : ST := FTr Z.
Definition f8 := M8.q.
Print Assumptions f8.

(* F9: chain *)
Module Type ST2. Parameter r : nat. End ST2.
Module FTh2 (Y : ST) : ST2. Definition r := Y.q. End FTh2.
Module M9 := FTh2 FThZ.
Definition f9 := M9.r.
Print Assumptions f9.

(* F10a and F10b: inside another module, transparent and sealed *)
Module O. Module M := FTh Z. End O.
Definition f10a := O.M.q.
Print Assumptions f10a.
Module Type OT. Declare Module M : ST. End OT.
Module Os : OT. Module M := FTh Z. End Os.
Definition f10b := Os.M.q.
Print Assumptions f10b.

(* F11: a functor declared inside a module *)
Module P. Module F (X : FT) : ST. Axiom a : nat. Definition q := a. End F. End P.
Module M11 := P.F Z.
Definition f11 := M11.q.
Print Assumptions f11.

(* F12: two args *)
Module F2 (X : FT) (Y : FT) : ST. Definition q := X.p + Y.p. End F2.
Module M12 := F2 Zb Z.
Definition f12 := M12.q.
Print Assumptions f12.

(* F13: same functor twice *)
Module Zc : FT. Axiom c : nat. Definition p := c. End Zc.
Module M13a := FThX Zb.
Module M13b := FThX Zc.
Definition f13 := M13a.q + M13b.q.
Print Assumptions f13.

(* F14: functor body is an application *)
Module G (X : FT) : ST := FTr X.
Module M14 := G Z.
Definition f14 := M14.q.
Print Assumptions f14.

(* U3: include of application in sealed module *)
Module M15 : ST. Include FTr Z. End M15.
Definition f15 := M15.q.
Print Assumptions f15.

(* F15: an alias of a functor, then applied *)
Module FA := FTh.
Module M16 := FA Z.
Definition f16 := M16.q.
Print Assumptions f16.

(* F16: a partial application *)
Module P1 := F2 Zb.
Module M17 := P1 Z.
Definition f17 := M17.q.
Print Assumptions f17.

(* F17: an application of a declared functor *)
Declare Module DF (X : FT) : ST.
Module M18 := DF Z.
Definition f18 := M18.q.
Print Assumptions f18.

(* F18: an alias of a sealed application *)
Module M21 := FTh Z.
Module M22 := M21.
Definition f22 := M22.q.
Print Assumptions f22.

(* F19: an application inside a functor body *)
Module G2 (X : FT) : ST. Module In := FTh X. Definition q := In.q. End G2.
Module M23 := G2 Z.
Definition f23 := M23.q.
Print Assumptions f23.

(* F20: a higher-order functor *)
Module Type FST (X : FT). Parameter q : nat. End FST.
Module H (F : FST) : ST. Module M := F Z. Definition q := M.q. End H.
Module HM := H FTh.
Definition f24 := HM.q.
Print Assumptions f24.

(* F21: a functor declared in a functor body, applied at the inner path *)
Module Type SK. Parameter k : nat. End SK.
Module GK (Y : FT). Module K (X : FT) : SK. Axiom a : nat. Definition k := a + Y.p. End K. End GK.
Module S1 := GK Zb.
Module ZK := S1.K Z.
Definition f25 := ZK.k.
Print Assumptions f25.

(* F22: a functor applied through a higher-order Apply and a partial Apply *)
Module Type FSIG (X : FT). Parameter q : nat. End FSIG.
Module Apply (X : FSIG) (Y : FT) := X Y.
Module AF := Apply FTh.
Module RA := Apply AF Z.
Definition f26 := RA.q.
Print Assumptions f26.

(* F23: a sealed submodule in the body of an unsealed functor *)
Module FU (X : FT). Module Inner : ST. Axiom a : nat. Definition q := a + X.p. End Inner. End FU.
Module MU := FU Zb.
Definition f27 := MU.Inner.q.
Print Assumptions f27.
