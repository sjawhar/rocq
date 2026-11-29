(* The library the config declares pre-checked: row F1's functor and its
   application, FThZ := FTh Z, outside the challenge's files; for row C21,
   O21, which holds the application RG, whose functor body declares A with
   the axiom ax, the sealed alias C of RG.A and y := C.x, and whose type
   declares y alone, so that the environment holds neither RG nor C; and,
   for row C24, FThPZ, which applies FThP, whose body declares the axiom a,
   whose type P is defined from the axiom b, and q := a. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
Module Type S21. Parameter x : nat. End S21.
Module Type SG21. Declare Module A : S21. End SG21.
Module G21 (Y : FT) : SG21. Module A. Axiom ax : nat. Definition x := ax. End A. End G21.
Module Type OS21. Parameter y : nat. End OS21.
Module O21 : OS21. Module RG := G21 Z. Module C : S21 := RG.A. Definition y := C.x. End O21.
Module FThP (X : FT) : ST.
  Axiom b : nat. Definition P := (fun _ : nat => nat) b. Axiom a : P. Definition q : nat := a.
End FThP.
Module FThPZ := FThP Z.
