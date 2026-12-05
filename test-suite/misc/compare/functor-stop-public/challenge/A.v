(* Rows C55 and C56 of misc/statement_report_functor.sh: thm1, to which the
   config permits Top.A.M.y, and thm6, to which it permits Top.A.M6.y, each
   the parameter of a plain sealed module. M's type shows the application
   R := F A that M declares; R6 := F A lies at the top. FT gives c the body
   (fun _ => 0) ax, while F's body gives it 0. *)

Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type MSR. Declare Module R : FT. Parameter y : nat. End MSR.
Module M : MSR. Module R := F A. Definition y : nat := 0. End M.
Module R6 := F A.
Module Type MS. Parameter y : nat. End MS.
Module M6 : MS. Definition y : nat := 0. End M6.

Theorem thm1 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm6 : exists n : nat, n = n.
Proof.
Admitted.
