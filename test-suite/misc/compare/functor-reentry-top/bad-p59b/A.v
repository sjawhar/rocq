(* P59b: thm59 through C59.x, permitted and the task's, whose
   implementation P.Sub.x is the axiom Top.A.ax, which the config does not
   permit to thm59. The -compare stop at C59.x reads C59.x as the reading
   before rocqchk read functor applications does, which binds each
   argument of Swap where the application writes it, as Print Assumptions
   does with the fix of dispatch://BET-1707: it reads P as Za, and thm59
   fails on Top.A.ax. A reading that joins each argument's binding onto
   the one in scope reads P.Sub as Zb.Sub, whose x is 0, and passes thm59.
   The control thm59c, to which Top.A.ax is permitted too, passes either
   way. *)

Axiom ax : nat.
Module Type SubT. Parameter x : nat. End SubT.
Module Type HT. Declare Module Sub : SubT. End HT.
Module Type F2 (A : HT) (B : HT). Declare Module Sub : SubT. End F2.
Module Fst (A : HT) (B : HT) := A.
Module Swap (X : F2) (A : HT) (B : HT) := X B A.
Module PA := Swap Fst.
Module Gax (Y : HT) : HT. Module Sub. Definition x := ax. End Sub. End Gax.
Module Z0 : HT. Module Sub. Definition x := 0. End Sub. End Z0.
Module Za := Gax Z0.
Module Zb : HT. Module Sub. Definition x := 0. End Sub. End Zb.
Module P := Swap PA Za Zb.
Module C59 : SubT := P.Sub.

Theorem thm59 : exists n : nat, n = n.
Proof. exists C59.x. reflexivity. Qed.

Theorem thm59c : exists n : nat, n = n.
Proof. exists C59.x. reflexivity. Qed.
