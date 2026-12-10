(* Rows F567 to F570 of misc/statement_report_functor.sh, library
   T.TwoBody: two modules that an alias links inside the body of a sealed
   functor, read through an application of it. In F567, F569 and F570, OUT
   hides both modules, so the environment holds neither and the reading
   that enters no functor application names neither. In F568 the target
   A0 is at top level, so the environment holds A0.loop. h2 also names
   A0.loop outside the application, so the reading that enters no functor
   application names A0.loop. A type
   that gives a field a body of its own makes that field a declaration of
   its own (check_closure.mli states the rule).
   - F567: B : S := A in F1's body: h1 names the flags of R1.A.loop and
     R1.B.loop, S's own definition.
   - F568: B : S := A0 in F2's body, A0 at top level: h2 names the flags of
     A0.loop and R2.B.loop.
   - F569: C : S := RG with RG := G X in F3's body, G not sealed: h3 names
     the flags of R3.RG.loop, G's body, and R3.C.loop, S's own definition.
   - F570: B := A in F4's body, an alias with no type, which the kernel
     links to A: h4 names the flag of R4.A.loop once; Print Assumptions
     names R4.A.loop and R4.B.loop (pinned). *)
Set Printing Fully Qualified.
Module Type S.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End S.
Module Type S0. End S0.
Module Z0. End Z0.
Module Type OUT. Parameter y : nat. End OUT.
Module F1 (X : S0) : OUT.
  Module A : S. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A.
  Module B : S := A.
  Definition y := A.loop 0 + B.loop 0.
End F1.
Module R1 := F1 Z0.
Definition h1 : nat := R1.y.
Module A0 : S. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A0.
Module F2 (X : S0) : OUT. Module B : S := A0. Definition y := B.loop 0. End F2.
Module R2 := F2 Z0.
Definition h2 : nat := A0.loop 0 + R2.y.
Module G (X : S0). #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End G.
Module F3 (X : S0) : OUT.
  Module RG := G X.
  Module C : S := RG.
  Definition y := RG.loop 0 + C.loop 0.
End F3.
Module R3 := F3 Z0.
Definition h3 : nat := R3.y.
Module F4 (X : S0) : OUT.
  Module A : S. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A.
  Module B := A.
  Definition y := A.loop 0 + B.loop 0.
End F4.
Module R4 := F4 Z0.
Definition h4 : nat := R4.y.
Print Assumptions h1.
Print Assumptions h2.
Print Assumptions h3.
Print Assumptions h4.
