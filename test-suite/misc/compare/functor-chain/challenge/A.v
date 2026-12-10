(* Row C33 of misc/statement_report_functor.sh: R33, sealed, applies V64 to
   the application B := FTh Z, whose functor body declares the axiom a,
   where V64 to V1 are functors that an expression defines, each applying
   the one below it to its parameter, and V1 applying the identity functor
   Id. The config permits Top.A.R33.q to thm33. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module B := FTh Z.
Module Id (X : ST) := X.
Module V1 (X : ST) := Id X. Module V2 (X : ST) := V1 X. Module V3 (X : ST) := V2 X. Module V4 (X : ST) := V3 X.
Module V5 (X : ST) := V4 X. Module V6 (X : ST) := V5 X. Module V7 (X : ST) := V6 X. Module V8 (X : ST) := V7 X.
Module V9 (X : ST) := V8 X. Module V10 (X : ST) := V9 X. Module V11 (X : ST) := V10 X. Module V12 (X : ST) := V11 X.
Module V13 (X : ST) := V12 X. Module V14 (X : ST) := V13 X. Module V15 (X : ST) := V14 X. Module V16 (X : ST) := V15 X.
Module V17 (X : ST) := V16 X. Module V18 (X : ST) := V17 X. Module V19 (X : ST) := V18 X. Module V20 (X : ST) := V19 X.
Module V21 (X : ST) := V20 X. Module V22 (X : ST) := V21 X. Module V23 (X : ST) := V22 X. Module V24 (X : ST) := V23 X.
Module V25 (X : ST) := V24 X. Module V26 (X : ST) := V25 X. Module V27 (X : ST) := V26 X. Module V28 (X : ST) := V27 X.
Module V29 (X : ST) := V28 X. Module V30 (X : ST) := V29 X. Module V31 (X : ST) := V30 X. Module V32 (X : ST) := V31 X.
Module V33 (X : ST) := V32 X. Module V34 (X : ST) := V33 X. Module V35 (X : ST) := V34 X. Module V36 (X : ST) := V35 X.
Module V37 (X : ST) := V36 X. Module V38 (X : ST) := V37 X. Module V39 (X : ST) := V38 X. Module V40 (X : ST) := V39 X.
Module V41 (X : ST) := V40 X. Module V42 (X : ST) := V41 X. Module V43 (X : ST) := V42 X. Module V44 (X : ST) := V43 X.
Module V45 (X : ST) := V44 X. Module V46 (X : ST) := V45 X. Module V47 (X : ST) := V46 X. Module V48 (X : ST) := V47 X.
Module V49 (X : ST) := V48 X. Module V50 (X : ST) := V49 X. Module V51 (X : ST) := V50 X. Module V52 (X : ST) := V51 X.
Module V53 (X : ST) := V52 X. Module V54 (X : ST) := V53 X. Module V55 (X : ST) := V54 X. Module V56 (X : ST) := V55 X.
Module V57 (X : ST) := V56 X. Module V58 (X : ST) := V57 X. Module V59 (X : ST) := V58 X. Module V60 (X : ST) := V59 X.
Module V61 (X : ST) := V60 X. Module V62 (X : ST) := V61 X. Module V63 (X : ST) := V62 X. Module V64 (X : ST) := V63 X.
Module R33 : ST := V64 B.

Theorem thm33 : exists n : nat, n = n.
Proof.
Admitted.
