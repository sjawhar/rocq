(* C6: thm1 through MS.q, the permitted sealed parameter of a plain sealed
   module, with no application on its path. The walk reads MS's
   implementation, as it does without an application, and reaches the
   axiom MS.a, which the config does not permit. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
Module FThZ := FTh Z.
Module FThN (X : FT) : ST. Definition q := 0. End FThN.
Module FThNZ := FThN Z.
Module FThG (X : FT) : ST.
  #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
  Definition q := 0 + (fun _ => 0) loop.
End FThG.
Module M7 := FThG Z.
Module MS : ST. Axiom a : nat. Definition q := a. End MS.
Module M21 := FTh Z.
Module M22 := M21.
Module Id (X : ST) := X.
Module E := Id M21.
Module S8 : ST. Definition q := M22.q. End S8.
Module S8e : ST. Definition q := E.q. End S8e.

Theorem thm1 : exists n : nat, n = n.
Proof. exists MS.q. reflexivity. Qed.

Theorem thm3 : exists n : nat, n = n.
Proof. exists FThZ.q. reflexivity. Qed.

Theorem thm7 : exists n : nat, n = n.
Proof. exists (S8.q + S8e.q). reflexivity. Qed.
