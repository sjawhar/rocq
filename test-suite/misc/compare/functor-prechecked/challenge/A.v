(* Rows C2, C4, C21, C24, C34, C36, C43 to C46 of
   misc/statement_report_functor.sh: the challenge declares FTh again, and
   no application of it, and Rd, sealed, which applies W64 to Bd, where W64
   to W1 are functors that an expression defines, each applying the one
   below it to its parameter, and W1 applying the identity functor Id34.
   P36 applies the unsealed FU36, whose body declares the sealed L, of type
   TL36, which declares M with SM36, where x is defined from
   Pre.Shared.O21.y; M's implementation defines x as 0; O36, sealed,
   defines y as P36.L.M.x. The config permits Pre.Shared.FThZ.a, the axiom
   of the pre-checked application,
   Top.A.FThZ.a, which the challenge does not declare, Pre.Shared.O21.C.x,
   a parameter of a module that the pre-checked library's sealed module O21
   hides, and Pre.Shared.FThPZ.a, an axiom of the pre-checked application
   FThPZ whose type rests on the axiom FThPZ.b, which it does not permit;
   thm36 alone permits Pre.Shared.O21.C.x, thm43 and thm46 alone
   Pre.Shared.O21P.C.x, whose type rests on the axiom Pre.Shared.b21, thm44
   alone Pre.Shared.Rf.A.f, a fixpoint whose guard check is bypassed, and
   thm45 alone Pre.Shared.Oi.Inner.x, defined from the axiom
   Pre.Shared.Oi.Inner.bax. *)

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
Proof.
Admitted.

Theorem thm21 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm34 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm36 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm43 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm44 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm45 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm46 : exists n : nat, n = n.
Proof.
Admitted.
