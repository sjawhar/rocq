(* Rows F645 and F646 of misc/statement_report_functor.sh: a label that a
   structure lists twice, an object and a module of one name, which the
   kernel registers apart (kernel/safe_typing.ml's add_field checks
   objects and modules against two sets of labels). Inside a sealed functor
   (as NestedId.v does for F577), S declares the constant N before the
   module N with its own flagged loop, and S2 declares them in the opposite
   order. Field_owner looks module steps up among module fields alone, so
   in both F1 (S) and F2 (S2), B.N.loop is the type's own declaration and
   both rows name both flags, matching Print Assumptions. *)
Set Printing Fully Qualified.
Module Type S0. End S0.
Module Z. End Z.
Module Type OUT. Parameter y : nat. End OUT.
Module Type S.
  Definition N : nat := 0.
  Module N.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End N.
End S.
Module Type S2.
  Module N.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  End N.
  Definition N : nat := 0.
End S2.
Module F1 (X : S0) : OUT.
  Module A : S.
    Definition N : nat := 0.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
  End A.
  Module B : S := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F1.
Module R1 := F1 Z.
Definition sb : nat := R1.y.
Module F2 (X : S0) : OUT.
  Module A : S2.
    Module N.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    End N.
    Definition N : nat := 0.
  End A.
  Module B : S2 := A.
  Definition y := A.N.loop 0 + B.N.loop 0.
End F2.
Module R2 := F2 Z.
Definition sb2 : nat := R2.y.
Print Assumptions sb.
Print Assumptions sb2.
