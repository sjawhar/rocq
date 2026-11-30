(* C50: an answer that hides a fixpoint whose guard check is bypassed from
   -compare, read one step further into a functor declared in the sealed
   module that holds it (row F121's shape). Ms's implementation defines f
   so, TS proves f with an opaque proof, and the module Sub of F's body
   defines q from f; C : TC := Id Sub declares q, and thm is proved through
   R.C.q. Sub's terms were typed inside F's body and inside Ms, which
   encloses F's declaration, so the closure reads Ms.f in Ms's
   implementation (dispatch://BET-1404/comment/acee5f77-fb23-4963-914c-b9f012fb9c13),
   and thm fails on the flag unsafe-fixpoint on Ms.f, which the config does
   not tolerate. A reading that drops Ms from the modules Sub's terms were
   typed inside, as C reaches Sub through an identity application, reads
   Ms.f as TS's opaque proof, names no flag and no axiom, and passes. The
   answer does not prove False from f, as the review of this reading's
   gap proposed (bad : False := n_Sn (f 0 0) (eq_refl : f 0 0 = S (f 0
   0)), with TC declaring bad): coqc stops with "Stack overflow" on each
   form tried, the review's two-argument f and a one-argument one, with
   that Definition, with exact_no_check of the term, and with change on
   n_Sn (f 0)'s type, since checking f 0 against S (f 0) unfolds the
   fixpoint again at each comparison. *)

Module Type T0. End T0.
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
Module A. End A.
Module R := Ms.F A.

Theorem thm : exists n : nat, n = n.
Proof. exists R.C.q. reflexivity. Qed.
Print Assumptions thm.
