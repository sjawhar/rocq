(* C55 and C56, the honest answer: thm1 and thm6 with no axiom. *)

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
Proof. exists 0. reflexivity. Qed.

Theorem thm6 : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
