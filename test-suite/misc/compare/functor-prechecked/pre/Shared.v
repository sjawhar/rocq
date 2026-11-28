(* The library the config declares pre-checked: row F1's functor and its
   application, FThZ := FTh Z, outside the challenge's files. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
