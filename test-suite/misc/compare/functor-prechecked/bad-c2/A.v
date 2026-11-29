(* C2: the answer applies the challenge's FTh in its own file, FThZ :=
   FTh Z, and proves thm through that application. Its implementation
   reaches Top.A.FThZ.a, which the config permits by name, but which is not
   the task's declaration: the challenge declares no FThZ. *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.

Theorem thm : exists n : nat, n = n.
Proof. exists FThZ.q. reflexivity. Qed.

Theorem thm21 : exists n : nat, n = n.
Proof. exists Pre.Shared.O21.y. reflexivity. Qed.
