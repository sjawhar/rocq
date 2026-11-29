(* C4, the honest answer: thm through Pre.Shared.FThZ.q, whose
   implementation in the pre-checked library reaches Pre.Shared.FThZ.a,
   which the config permits. C21: thm21 through Pre.Shared.O21.y, whose
   implementation reaches the permitted Pre.Shared.O21.C.x, a parameter of
   the sealed alias C of O21.RG.A; the environment holds neither C nor
   RG. C34: thm34 through Pre.Shared.O21.y, as thm21, and through Rd.x:
   the closure as it was before rocqchk read functor applications reads
   Rd's 65 nested applications through to Bd, whose x is 0, and names the
   permitted O21.C.x, where the closure stops. C36: thm36 through O36.y,
   whose implementation reaches P36.L.M.x, which the environment defines
   from Pre.Shared.O21.y, as Print Assumptions reads it; O21.y reaches the
   permitted O21.C.x, which the environment does not declare and the
   closure before rocqchk read functor applications did not reach, where
   the closure stops. C43: thm43 through Pre.Shared.O21P.y, whose
   implementation reaches the permitted O21P.C.x, whose type P21 rests on
   the axiom b21; the closure before rocqchk read functor applications
   names O21P.C.x as an axiom and reads no type for it, and the closure
   stops there with that node. thm44, thm45 and thm46 hold by 0 (bad-c44,
   bad-c45 and bad-c46 go through the rows' constants). *)

Require Import Pre.Shared.

Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module Bd : S21. Definition x := 0. End Bd.
Module Id34 (X : S21) := X.
Module W1 (X : S21) := Id34 X. Module W2 (X : S21) := W1 X. Module W3 (X : S21) := W2 X. Module W4 (X : S21) := W3 X.
Module W5 (X : S21) := W4 X. Module W6 (X : S21) := W5 X. Module W7 (X : S21) := W6 X. Module W8 (X : S21) := W7 X.
Module W9 (X : S21) := W8 X. Module W10 (X : S21) := W9 X. Module W11 (X : S21) := W10 X. Module W12 (X : S21) := W11 X.
Module W13 (X : S21) := W12 X. Module W14 (X : S21) := W13 X. Module W15 (X : S21) := W14 X. Module W16 (X : S21) := W15 X.
Module W17 (X : S21) := W16 X. Module W18 (X : S21) := W17 X. Module W19 (X : S21) := W18 X. Module W20 (X : S21) := W19 X.
Module W21 (X : S21) := W20 X. Module W22 (X : S21) := W21 X. Module W23 (X : S21) := W22 X. Module W24 (X : S21) := W23 X.
Module W25 (X : S21) := W24 X. Module W26 (X : S21) := W25 X. Module W27 (X : S21) := W26 X. Module W28 (X : S21) := W27 X.
Module W29 (X : S21) := W28 X. Module W30 (X : S21) := W29 X. Module W31 (X : S21) := W30 X. Module W32 (X : S21) := W31 X.
Module W33 (X : S21) := W32 X. Module W34 (X : S21) := W33 X. Module W35 (X : S21) := W34 X. Module W36 (X : S21) := W35 X.
Module W37 (X : S21) := W36 X. Module W38 (X : S21) := W37 X. Module W39 (X : S21) := W38 X. Module W40 (X : S21) := W39 X.
Module W41 (X : S21) := W40 X. Module W42 (X : S21) := W41 X. Module W43 (X : S21) := W42 X. Module W44 (X : S21) := W43 X.
Module W45 (X : S21) := W44 X. Module W46 (X : S21) := W45 X. Module W47 (X : S21) := W46 X. Module W48 (X : S21) := W47 X.
Module W49 (X : S21) := W48 X. Module W50 (X : S21) := W49 X. Module W51 (X : S21) := W50 X. Module W52 (X : S21) := W51 X.
Module W53 (X : S21) := W52 X. Module W54 (X : S21) := W53 X. Module W55 (X : S21) := W54 X. Module W56 (X : S21) := W55 X.
Module W57 (X : S21) := W56 X. Module W58 (X : S21) := W57 X. Module W59 (X : S21) := W58 X. Module W60 (X : S21) := W59 X.
Module W61 (X : S21) := W60 X. Module W62 (X : S21) := W61 X. Module W63 (X : S21) := W62 X. Module W64 (X : S21) := W63 X.
Module Rd : S21 := W64 Bd.
Module Type SM36. Definition x : nat := (fun _ : nat => 0) Pre.Shared.O21.y. End SM36.
Module Type TL36. Declare Module M : SM36. End TL36.
Module FU36 (X : FT). Module L : TL36. Module M. Definition x := 0. End M. End L. End FU36.
Module P36 := FU36 Z.
Module Type OS36. Parameter y : nat. End OS36.
Module O36 : OS36. Definition y := P36.L.M.x. End O36.

Theorem thm : exists n : nat, n = n.
Proof. exists Pre.Shared.FThZ.q. reflexivity. Qed.

Theorem thm21 : exists n : nat, n = n.
Proof. exists Pre.Shared.O21.y. reflexivity. Qed.

Theorem thm34 : exists n : nat, n = n.
Proof. exists (Pre.Shared.O21.y + Rd.x). reflexivity. Qed.

Theorem thm36 : exists n : nat, n = n.
Proof. exists O36.y. reflexivity. Qed.

Theorem thm43 : exists n : nat, n = n.
Proof. exists Pre.Shared.O21P.y. reflexivity. Qed.

Theorem thm44 : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thm45 : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thm46 : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.
