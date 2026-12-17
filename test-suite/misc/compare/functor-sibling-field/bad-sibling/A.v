(* thm through M.bad, the sibling of the permitted M.good: F's body defines
   bad from BadImpl.v, which rests on the axiom ba. The report names
   M.BadImpl.ba, which the config does not permit. *)

Module Type FT. Parameter p : nat. End FT.
Module Type GT. Parameter good : nat. Parameter bad : nat. End GT.
Module Z : FT. Definition p := 0. End Z.
Module F (X : FT) : GT.
  Module GoodImpl. Axiom ga : nat. Definition v := ga. End GoodImpl.
  Module BadImpl. Axiom ba : nat. Definition v := ba. End BadImpl.
  Definition good := GoodImpl.v.
  Definition bad := BadImpl.v.
End F.
Module M := F Z.

Theorem thm : exists n : nat, n = n.
Proof. exists M.bad. reflexivity. Qed.
