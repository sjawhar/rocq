(* Rows F571 to F573 of misc/statement_report_functor.sh, library
   T.Manifest: ascribed aliases in the body of a sealed functor whose
   signature gives loop a user-written same-label manifest alias to the
   target, with a declaration-local guard-check flag. A Const body alone
   does not make a kernel strengthening alias: the alias field has its
   own canonical name and no delta link to the target. Each statement
   names both flags, as Print Assumptions does.
   - F571: B : SL := A, with SL's Definition loop := A.loop, inside F1.
   - F572: B : SL := A0 inside F2, with A0 at top level.
   - F573: C : SL := RG, with SL's Definition loop := RG.loop and
     RG := G X, inside F3. *)
Set Printing Fully Qualified.
Module Type S0. End S0.
Module Z. End Z.
Module Type OUT. Parameter y : nat. End OUT.
Module F1 (X : S0) : OUT.
  Module A. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A.
  Module Type SL. #[bypass_check(guard)] Definition loop := A.loop. End SL.
  Module B : SL := A.
  Definition y := A.loop 0 + B.loop 0.
End F1.
Module R1 := F1 Z.
Definition h1 : nat := R1.y.
Module A0. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A0.
Module F2 (X : S0) : OUT.
  Module Type SL. #[bypass_check(guard)] Definition loop := A0.loop. End SL.
  Module B : SL := A0.
  Definition y := B.loop 0.
End F2.
Module R2 := F2 Z.
Definition h2 : nat := A0.loop 0 + R2.y.
Module G (X : S0). #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End G.
Module F3 (X : S0) : OUT.
  Module RG := G X.
  Module Type SL. #[bypass_check(guard)] Definition loop := RG.loop. End SL.
  Module C : SL := RG.
  Definition y := RG.loop 0 + C.loop 0.
End F3.
Module R3 := F3 Z.
Definition h3 : nat := R3.y.
Print Assumptions h1.
Print Assumptions h2.
Print Assumptions h3.
