(* P59b, the honest answer: thm59 with no axiom, and the control thm59c
   through C59.x, whose implementation P.Sub.x is ax, permitted to it. *)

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
Proof. exists 0. reflexivity. Qed.

Theorem thm59c : exists n : nat, n = n.
Proof. exists C59.x. reflexivity. Qed.
