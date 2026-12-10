(* Rows F155 (f155) to F157 (f157) of misc/statement_report_functor.sh, in
   the library T.AlArg: a plain sealed module reads an object of C.x, the
   submodule x of the alias C := R.Sub, where R := F A applies the sealed
   functor F (X : TX) : FR whose body is Sub := X. FR gives Sub the type S0,
   whose x gives c the body (fun _ => 0) ax (F155), gives f an opaque lemma
   (F156) and gives the constructor k the type (fun _ => nat) ax -> t
   (F157), while the argument's implementation A.x gives c the body 0, f a
   fixpoint whose guard check is bypassed, and k the type nat -> t. C's link
   and C.x's, followed to their end, reach A and A.x, but C's source R.Sub
   lies under the application R, so C.x is read through R, and the term,
   typed against C's public declaration, reads that declaration, as Print
   Assumptions does: F155 and F157 name T.AlArg.ax, F156 is closed. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type SX.
  Definition c : nat := (fun _ : nat => 0) ax.
  Lemma f : nat -> nat. Proof. exact (fun n => n). Qed.
  Inductive t : Set := k : (fun _ : nat => nat) ax -> t.
End SX.
Module Type S0. Declare Module x : SX. End S0.
Module Type TXX.
  Definition c : nat := 0.
  Parameter f : nat -> nat.
  Inductive t : Set := k : nat -> t.
End TXX.
Module Type TX. Declare Module x : TXX. End TX.
Module A.
  Module x.
    Definition c : nat := 0.
    #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat := f n.
    Inductive t : Set := k : nat -> t.
  End x.
End A.
Module Type FR. Declare Module Sub : S0. End FR.
Module F (X : TX) : FR. Module Sub := X. End F.
Module R := F A.
Module C := R.Sub.
Module Type OS. Parameter y : nat. End OS.

(* F155: a constant whose public body names an axiom *)
Module O155 : OS. Definition y : nat := C.x.c. End O155.
Definition f155 := O155.y.
Print Assumptions f155.

(* F156: an opaque public lemma over an unguarded implementation *)
Module O156 : OS. Definition y : nat := (fun _ : nat -> nat => 0) C.x.f. End O156.
Definition f156 := O156.y.
Print Assumptions f156.

(* F157: a match on a constructor whose public type names an axiom *)
Module O157 : OS. Definition y : nat := match C.x.k 0 with C.x.k n => n end. End O157.
Definition f157 := O157.y.
Print Assumptions f157.
