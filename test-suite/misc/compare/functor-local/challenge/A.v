(* Rows C1, C3, C5 to C8 of misc/statement_report_functor.sh (the spec's
   -compare rows): sealed functor applications declared in a challenge
   file. FThZ applies FTh, whose body declares the axiom a; FThNZ applies
   FThN, whose body has no axiom; M7 applies FThG, whose body holds a
   fixpoint with its guard check bypassed; MS is a plain sealed module, no
   application, whose implementation declares the axiom a; M22 is an alias
   of the application M21, and E applies the identity functor Id to it; S8
   and S8e are plain sealed modules whose implementations read M22.q and
   E.q. The config permits Top.A.FThZ.q, Top.A.MS.q, Top.A.M21.q and
   Top.A.FThZ2.q, which the challenge does not declare. *)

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
Proof.
Admitted.

Theorem thm3 : exists n : nat, n = n.
Proof.
Admitted.

Theorem thm7 : exists n : nat, n = n.
Proof.
Admitted.
