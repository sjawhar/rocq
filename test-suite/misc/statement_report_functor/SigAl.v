(* Rows F586 to F593 of misc/statement_report_functor.sh, library T.SigAl:
   a module ascribed a type that makes a field another module's than its
   implementation's, inside a sealed functor body whose type hides them all
   (Module_reading.resolve_path, check_closure.mli states the rule).
   - F586: B : T with Module N := Y := A, where A.N is not Y: R1.B.N.loop is
     the kernel's R1.Y.loop, not R1.A.N.loop; two flags.
   - F587: the same, the term also naming Y.loop: R1.B.N.loop and
     R1.Y.loop are one declaration, named once as R1.Y.loop, beside
     R1.A.N.loop (Print Assumptions names the three, pinned).
   - F588: B : TY := A, where TY writes Include Y and Y.x is an axiom
     declared with guard checking off: TY gives x the alias Y.x, not A.x, so
     R2.B.x is not R2.A.x (the flags of R2.A.x, R2.B.x and R2.Y.x).
   - F589: B : TY := A, where TY writes Module N := Y: as F586.
   - F590, F591: the sealed structure B : T with Module N := Y, whose body
     writes Module N := A.N: as F586 and F587, in R4.
   - F592, F593: B := G X, where the functor G (W : S0) : T with Module
     N := Y writes Module N := A.N in its body: as F586 and F587, in R5. *)
Set Printing Fully Qualified.
Module Type S0. End S0.
Module Z. End Z.
Module Type OUT. Parameter y : nat. Parameter y2 : nat. End OUT.
Module Type S.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End S.
Module Type T. Declare Module N : S. End T.
Module F1 (X : S0) : OUT.
  Module Y : S.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End Y.
  Module A.
    Module N : S.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : T with Module N := Y := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
  Definition y2 := A.N.loop 0 + B.N.loop 0 + Y.loop 0.
End F1.
Module R1 := F1 Z.
Definition h86 : nat := R1.y.
Definition h87 : nat := R1.y2.
Module Type OUT1. Parameter y : nat. End OUT1.
Module F2 (X : S0) : OUT1.
  Module Y.
    Unset Guard Checking.
    Axiom x : nat.
    Set Guard Checking.
  End Y.
  Module Type TY. Include Y. End TY.
  Module A.
    Unset Guard Checking.
    Definition x := Y.x.
    Set Guard Checking.
  End A.
  Module B : TY := A.
  Definition y := A.x + B.x.
End F2.
Module R2 := F2 Z.
Definition h88 : nat := R2.y.
Module F3 (X : S0) : OUT1.
  Module Y : S.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End Y.
  Module A.
    Module N : S.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module Type TY. Module N := Y. End TY.
  Module B : TY := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F3.
Module R3 := F3 Z.
Definition h89 : nat := R3.y.
Module F4 (X : S0) : OUT.
  Module Y : S.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End Y.
  Module A.
    Module N : S.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : T with Module N := Y.
    Module N := A.N.
  End B.
  Definition y := A.N.loop 0 + B.N.loop 0.
  Definition y2 := A.N.loop 0 + B.N.loop 0 + Y.loop 0.
End F4.
Module R4 := F4 Z.
Definition h90 : nat := R4.y.
Definition h91 : nat := R4.y2.
Module F5 (X : S0) : OUT.
  Module Y : S.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End Y.
  Module A.
    Module N : S.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module G (W : S0) : T with Module N := Y.
    Module N := A.N.
  End G.
  Module B := G X.
  Definition y := A.N.loop 0 + B.N.loop 0.
  Definition y2 := A.N.loop 0 + B.N.loop 0 + Y.loop 0.
End F5.
Module R5 := F5 Z.
Definition h92 : nat := R5.y.
Definition h93 : nat := R5.y2.
Print Assumptions h86.
Print Assumptions h87.
Print Assumptions h88.
Print Assumptions h89.
Print Assumptions h90.
Print Assumptions h91.
Print Assumptions h92.
Print Assumptions h93.
