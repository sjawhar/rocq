(* C4, the honest answer: thm through Pre.Shared.FThZ.q, whose
   implementation in the pre-checked library reaches Pre.Shared.FThZ.a,
   which the config permits. C21: thm21 through Pre.Shared.O21.y, whose
   implementation reaches the permitted Pre.Shared.O21.C.x, a parameter of
   the sealed alias C of O21.RG.A; the environment holds neither C nor
   RG. *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.

Theorem thm : exists n : nat, n = n.
Proof. exists Pre.Shared.FThZ.q. reflexivity. Qed.

Theorem thm21 : exists n : nat, n = n.
Proof. exists Pre.Shared.O21.y. reflexivity. Qed.
