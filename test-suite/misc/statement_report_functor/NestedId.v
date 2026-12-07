(* Rows F577 to F585, F594 and F595 of misc/statement_report_functor.sh, library
   T.NestedId: nested submodules inside the body of a sealed functor
   whose type hides them, testing top-down declaration identity in
   Module_reading.resolve_path (check_closure.mli states the rule).
   - F577: B : S := A where S declares Module N with its own flagged loop:
     R1.A.N.loop and R1.B.N.loop are two declarations.
   - F578: sealed structure B : S writing Module N := A.N inside its body:
     B's type S still declares N.loop of its own, so R2.A.N.loop and
     R2.B.N.loop are two declarations.
   - F579: C := B over B : S := A, referencing A, B and C: C.N.loop
     resolves to B.N.loop and merges with it, not past B to A.N.loop;
     two flags (A.N.loop and B.N.loop); Print Assumptions names all three.
   - F580: the same C := B over B : S := A, referencing only A and C:
     C.N.loop resolves to B.N.loop, distinct from A.N.loop, so both flags
     stay.
   - F581: nested manifest Definition loop := A.N.loop in SL.N with its
     own guard flag: R4.A.N.loop and R4.B.N.loop are two declarations.
   - F582: nested inductive I in SI.N bypassing positivity: R5.AI.N.I and
     R5.BI.N.I are two declarations.
   - F583 (control): B : SU := A where SU declares N.loop without a body
     (Parameter): R6.B.N.loop crosses to R6.A.N.loop; one flag.
   - F584 (control): unsealed Module B. Module N := A.N. End B.: kernel
     links N to A.N; one flag (Print Assumptions names both).
   - F585 (control): B : SN := A where SN writes Module N := A.N: the
     type's N is kernel-linked to A.N, so SN does not own N.loop; one flag
     (Print Assumptions names both).
   - F594: B : TA := A, where TA writes Include A and A.x is an axiom
     declared with guard checking off, inside the unsealed Module M: TA
     gives B.x the alias that strengthening makes of A.x, so R9.M.B.x is
     R9.M.A.x; one axiom and one flag, as F595.
   - F595 (control): the same with no Module M around it, in R10. *)
Set Printing Fully Qualified.
Module Type S0. End S0.
Module Z. End Z.
Module Type OUT. Parameter y : nat. End OUT.
Module Type OUT2. Parameter y : nat. Parameter y2 : nat. End OUT2.
Module Type S.
  Module N.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End N.
End S.
Module F1 (X : S0) : OUT.
  Module A : S.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : S := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F1.
Module R1 := F1 Z.
Definition h77 : nat := R1.y.
Module F2 (X : S0) : OUT.
  Module A : S.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : S.
    Module N := A.N.
  End B.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F2.
Module R2 := F2 Z.
Definition h78 : nat := R2.y.
Module F3 (X : S0) : OUT2.
  Module A : S.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : S := A.
  Module C := B.
  Definition y := A.N.loop 0 + B.N.loop 0 + C.N.loop 0.
  Definition y2 := A.N.loop 0 + C.N.loop 0.
End F3.
Module R3 := F3 Z.
Definition h79 : nat := R3.y.
Definition h80 : nat := R3.y2.
Module F4 (X : S0) : OUT.
  Module A.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module Type SL.
    Module N.
      #[bypass_check(guard)] Definition loop := A.N.loop.
    End N.
  End SL.
  Module B : SL := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F4.
Module R4 := F4 Z.
Definition h81 : nat := R4.y.
Module Type SI.
  Module N.
    #[bypass_check(positivity)] Inductive I := c : (I -> nat) -> I.
  End N.
End SI.
Module F5 (X : S0) : OUT.
  Module AI : SI.
    Module N.
      #[bypass_check(positivity)] Inductive I := c : (I -> nat) -> I.
    End N.
  End AI.
  Module BI : SI := AI.
  Definition y := let _ : AI.N.I -> BI.N.I -> nat := fun _ _ => 0 in 0.
End F5.
Module R5 := F5 Z.
Definition h82 : nat := R5.y.
Module Type SU.
  Module N.
    Parameter loop : nat -> nat.
  End N.
End SU.
Module F6 (X : S0) : OUT.
  Module A.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : SU := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F6.
Module R6 := F6 Z.
Definition h83 : nat := R6.y.
Module F7 (X : S0) : OUT.
  Module A.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B.
    Module N := A.N.
  End B.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F7.
Module R7 := F7 Z.
Definition h84 : nat := R7.y.
Module F8 (X : S0) : OUT.
  Module A.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module Type SN.
    Module N := A.N.
  End SN.
  Module B : SN := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F8.
Module R8 := F8 Z.
Definition h85 : nat := R8.y.
Module F9 (X : S0) : OUT.
  Module M.
    Module A.
      Unset Guard Checking.
      Axiom x : nat.
      Set Guard Checking.
    End A.
    Module Type TA. Include A. End TA.
    Module B : TA := A.
  End M.
  Definition y := M.A.x + M.B.x.
End F9.
Module R9 := F9 Z.
Definition h94 : nat := R9.y.
Module F10 (X : S0) : OUT.
  Module A.
    Unset Guard Checking.
    Axiom x : nat.
    Set Guard Checking.
  End A.
  Module Type TA. Include A. End TA.
  Module B : TA := A.
  Definition y := A.x + B.x.
End F10.
Module R10 := F10 Z.
Definition h95 : nat := R10.y.
Print Assumptions h77.
Print Assumptions h78.
Print Assumptions h79.
Print Assumptions h80.
Print Assumptions h81.
Print Assumptions h82.
Print Assumptions h83.
Print Assumptions h84.
Print Assumptions h85.
Print Assumptions h94.
Print Assumptions h95.
