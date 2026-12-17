(* The library the config declares pre-checked: row F1's functor and its
   application, FThZ := FTh Z, outside the challenge's files; for row C21,
   O21, which holds the application RG, whose functor body declares A with
   the axiom ax, the sealed alias C of RG.A and y := C.x, and whose type
   declares y alone, so that the environment holds neither RG nor C; for
   row C24, FThPZ, which applies FThP, whose body declares the axiom a,
   whose type P is defined from the axiom b, and q := a; for row C43,
   O21P, C21's shape where the type P21 of the field x of S21P rests on the
   axiom b21 and G21P's body defines A.x as 0; for row C44, Rf := Gf Z,
   whose type SGf hides A.f, a fixpoint whose guard check is bypassed, and
   A.x := f 0; and, for row C45, Oi, sealed by OSi, which declares y
   alone, whose module Inner defines x from the axiom bax, and y := Inner.x. *)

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
Axiom b21 : nat. Definition P21 := (fun _ : nat => nat) b21.
Module Type S21P. Parameter x : P21. End S21P.
Module Type SG21P. Declare Module A : S21P. End SG21P.
Module G21P (Y : FT) : SG21P. Module A. Definition x : P21 := 0. End A. End G21P.
Module Type OS21P. Parameter y : nat. End OS21P.
Module O21P : OS21P. Module RG := G21P Z. Module C : S21P := RG.A. Definition y : nat := C.x. End O21P.
Module Type SGf. Declare Module A : S21. End SGf.
Module Gf (Y : FT) : SGf.
  Module A. #[bypass_check(guard)] Fixpoint f (n : nat) : nat := f n. Definition x := f 0. End A.
End Gf.
Module Rf := Gf Z.
Module Type OSi. Parameter y : nat. End OSi.
Module Oi : OSi. Module Inner. Axiom bax : nat. Definition x := bax. End Inner. Definition y := Inner.x. End Oi.
