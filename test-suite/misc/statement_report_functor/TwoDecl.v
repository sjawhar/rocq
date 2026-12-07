(* Rows F563 to F565 of misc/statement_report_functor.sh, library
   T.TwoDecl: two modules that the kernel holds as two declarations, linked
   by an alias, in a closure that also reads a functor application. Each
   closure names the flag of each declaration, as Print Assumptions does
   (check_closure.mli states the rule).
   - F563: B : S := A beside the application RF := F Z, whose body reaches
     the axiom a: s63 names RF.a and the flags of A.loop and B.loop.
   - F564: C : SL := RG, an ascribed alias of the application RG := G Z,
     where SL, the alias's own type, gives loop a definition that bypasses
     the guard check, as G's body does: s64 names the flags of C.loop and
     RG.loop.
   - F565: A.loop and B.loop reached only through the body of the sealed
     functor FAB, applied as RAB := FAB Z: s65 names the flags of A.loop
     and B.loop. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type S.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End S.
Module A : S.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End A.
Module B : S := A.
Module F (X : FT) : ST. Axiom a : nat. Definition q := a. End F.
Module RF := F Z.
Definition s63 : nat := A.loop 0 + B.loop 0 + RF.q.
Module G (X : FT).
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End G.
Module RG := G Z.
Module Type SL.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End SL.
Module C : SL := RG.
Definition s64 : nat := C.loop 0 + RG.loop 0.
Module FAB (X : FT) : ST. Definition q := A.loop 0 + B.loop 0. End FAB.
Module RAB := FAB Z.
Definition s65 : nat := RAB.q.
Print Assumptions s63.
Print Assumptions s64.
Print Assumptions s65.
