(* Row F139 (f3) of misc/statement_report_functor.sh, in the library
   T.EnclIn3: EnclIn.v's F122 one functor level deeper: H declared in G's
   body, G in F's body, F in the sealed M3 whose implementation defines the
   fixpoint f whose guard check is bypassed, U3 := S3.H A with
   S3 := R3.G A and R3 := M3.F A. H's body was typed inside G's and F's
   bodies and inside M3, so it keeps M3's implementation of f, and the
   report names the flag unsafe-fixpoint on T.EnclIn3.M3.f, where Print
   Assumptions is closed, as on F122. *)
Set Printing Fully Qualified.
Module Type T0. End T0.
Module A. End A.
Module Type TH (Z : T0). Parameter q : nat. End TH.
Module Type TG (Y : T0). Declare Module H : TH. End TG.
Module Type FT3 (X : T0). Declare Module G : TG. End FT3.
Module Type TS3.
  Lemma f : nat -> nat -> nat. Proof. exact (fun _ _ => O). Qed.
  Declare Module F : FT3.
End TS3.
Module M3 : TS3.
  #[bypass_check(guard)] Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  Module F (X : T0).
    Module G (Y : T0).
      Module H (Z : T0). Definition q := (fun _ : nat -> nat -> nat => 0) f. End H.
    End G.
  End F.
End M3.
Module R3 := M3.F A.
Module S3 := R3.G A.
Module U3 := S3.H A.
Definition f3 := U3.q.
Print Assumptions f3.
