(* C59: an answer that proves thm through row F177's shape
   (statement_report_functor/AppSeal.v), with nothing permitted: I := Impl A
   in the plain sealed module Ms, whose type TS gives I the type IT, where f0
   is an opaque lemma, while Impl's body defines f0 as a fixpoint whose guard
   check is bypassed. x0 in Ms was typed against I as Impl A, and typechecks
   only by unfolding that fixpoint, so the closure reads Ms.I.f0 as Impl's
   body gives it, the declaration in scope where x0 was typed
   (dispatch://BET-1404/comment/41166c5d-a03a-4e91-a972-d16601cc18a4), and
   thm fails on the flag unsafe-fixpoint on Ms.I.f0, which the config does
   not tolerate. A reading that takes TS's I for Ms.I.f0 reads the opaque
   lemma, names no flag and no axiom, and passes. *)

Module Type T0. End T0.
Module A. End A.
Module Impl (Y : T0).
  #[bypass_check(guard)]
  Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
End Impl.
Module Type IT. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. End IT.
Module Type TS. Declare Module I : IT. Parameter x0 : nat. End TS.
Module Ms : TS.
  Module I := Impl A.
  Definition x0 : nat := (fun _ : I.f0 O = O => O) eq_refl.
End Ms.

Theorem thm : exists n : nat, n = n.
Proof. exists Ms.x0. reflexivity. Qed.
