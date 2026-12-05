(* The honest answer for row C47: thm47 rests on Pre.Shared.Oz.y, whose
   implementation reaches Pre.Shared.bz; the config permits it, so thm47
   passes. *)

Require Import Pre.Shared.

Theorem thm47 : exists n : nat, n = n.
Proof. exists Oz.y. reflexivity. Qed.
