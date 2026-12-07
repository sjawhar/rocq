(* Rows F555 to F558 and F566 of misc/statement_report_functor.sh, library
   T.NoApp: two modules linked by an alias, read through no functor
   application. Each closure names the flag of each name, as the reading
   that enters no functor application does and as Print Assumptions does
   (check_closure.mli states the rule).
   - F555: B : S := A, an ascribed alias, whose loop is S's own, which the
     kernel checked on its own: s5 names the flags of A.loop and B.loop.
   - F556: B.loop alone.
   - F557: B2 := A, an alias with no type: s5c names the flags of A.loop
     and B2.loop.
   - F558: BI : SI := AI, an ascribed alias of a module whose inductive I
     bypasses the positivity check, as SI's does: s6 names the flags of
     AI.I and BI.I.
   - F566: O : UO, whose type hides Hid and Sub := Hid of its
     implementation, where z names Hid.loop and Sub.loop: s7 names the flag
     of each name. *)
Set Printing Fully Qualified.
Module Type S.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End S.
Module A : S.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
End A.
Module B : S := A.
Module B2 := A.
Definition s5 : nat := A.loop 0 + B.loop 0.
Definition s5b : nat := B.loop 0.
Definition s5c : nat := A.loop 0 + B2.loop 0.
Module Type SI.
  #[bypass_check(positivity)] Inductive I := c : (I -> nat) -> I.
End SI.
Module AI : SI.
  #[bypass_check(positivity)] Inductive I := c : (I -> nat) -> I.
End AI.
Module BI : SI := AI.
Definition s6 : nat := let _ : AI.I -> BI.I -> nat := fun _ _ => 0 in 0.
Module Type UO. Parameter z : nat. End UO.
Module O : UO.
  Module Hid. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End Hid.
  Module Sub := Hid.
  Definition z := Hid.loop 0 + Sub.loop 0.
End O.
Definition s7 : nat := O.z.
Print Assumptions s5.
Print Assumptions s5b.
Print Assumptions s5c.
Print Assumptions s6.
Print Assumptions s7.
