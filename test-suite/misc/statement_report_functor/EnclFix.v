(* Row F115 (f115) of misc/statement_report_functor.sh, in the library
   T.EnclFix: U7's flag in a functor declared inside the sealed module that
   holds it. Ms's implementation defines f as a fixpoint whose guard check
   is bypassed, TS proves f with an opaque proof, and the body of Ms's
   functor F uses f, typed against Ms's implementation of f, which encloses
   F's declaration. R := Ms.F A reads F's body: the report names the flag
   unsafe-fixpoint on T.EnclFix.Ms.f, as U7's form does, where Print
   Assumptions is closed (the architect,
   dispatch://BET-1404/comment/acee5f77-fb23-4963-914c-b9f012fb9c13). *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module Type FT (X : T0). Parameter q : nat. End FT.
Module Type TS.
  Lemma f : nat -> nat -> nat. Proof. exact (fun _ _ => O). Qed.
  Declare Module F : FT.
End TS.
Module Ms : TS.
  #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  Module F (X : T0). Definition q := (fun _ : nat -> nat -> nat => 0) f. End F.
End Ms.
Module A. End A.
Module R := Ms.F A.
Definition f115 := R.q.
Print Assumptions f115.
