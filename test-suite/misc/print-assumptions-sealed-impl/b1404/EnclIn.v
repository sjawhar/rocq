(* Rows F121 (f121), F122 (f122) and F123 (f123) of
   misc/statement_report_functor.sh, in the library T.EnclIn: F115's shape
   (EnclFix.v), U7's flag in a functor declared inside the sealed module
   that holds the fixpoint f, read one step further in. Each sealed module's
   implementation defines f as a fixpoint whose guard check is bypassed,
   its type proves f with an opaque proof, and its functor F's body uses f,
   typed against that implementation. F121: a submodule C of F's body that
   an identity application of its sibling Sub implements (Ms). F122: a
   functor G declared in F's body, applied in turn, Sb := Rb.G A (Mb).
   F123: F read through an identity application of the sealed module,
   Mi := IdS Mc and Rc := Mi.F A, where F's body names f under Mi. A term
   keeps the implementation view of each module it was typed inside: F's
   body, the sealed module that encloses F's declaration, and, for G or
   Sub, F's body and that module too
   (dispatch://BET-1404/comment/acee5f77-fb23-4963-914c-b9f012fb9c13). So
   the report names the flag unsafe-fixpoint on f, as F115 does, where
   Print Assumptions is closed. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A. End A.

Module Type TC. Parameter q : nat. End TC.
Module Id (X : TC) := X.
Module Type FT (X : T0). Declare Module C : TC. End FT.
Module Type TS.
  Lemma f : nat -> nat -> nat. Proof. exact (fun _ _ => O). Qed.
  Declare Module F : FT.
End TS.
Module Ms : TS.
  #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  Module F (X : T0).
    Module Sub. Definition q := (fun _ : nat -> nat -> nat => 0) f. End Sub.
    Module C : TC := Id Sub.
  End F.
End Ms.
Module R := Ms.F A.
Definition f121 := R.C.q.
Print Assumptions f121.

Module Type TG (X : T0). Parameter q : nat. End TG.
Module Type FTb (X : T0). Declare Module G : TG. End FTb.
Module Type TSb.
  Lemma f : nat -> nat -> nat. Proof. exact (fun _ _ => O). Qed.
  Declare Module F : FTb.
End TSb.
Module Mb : TSb.
  #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  Module F (X : T0).
    Module G (Y : T0). Definition q := (fun _ : nat -> nat -> nat => 0) f. End G.
  End F.
End Mb.
Module Rb := Mb.F A.
Module Sb := Rb.G A.
Definition f122 := Sb.q.
Print Assumptions f122.

Module Type FTc (X : T0). Parameter q : nat. End FTc.
Module Type TSc.
  Lemma f : nat -> nat -> nat. Proof. exact (fun _ _ => O). Qed.
  Declare Module F : FTc.
End TSc.
Module Mc : TSc.
  #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  Module F (X : T0). Definition q := (fun _ : nat -> nat -> nat => 0) f. End F.
End Mc.
Module IdS (X : TSc) := X.
Module Mi := IdS Mc.
Module Rc := Mi.F A.
Definition f123 := Rc.q.
Print Assumptions f123.
