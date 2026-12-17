(* The honest answer: thm through M.good, the permitted parameter. The
   -compare stop at M.good reads it as the reading that does not enter
   functor applications does, so the axiom ga that F's body defines good from
   is not reached. *)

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
Proof. exists M.good. reflexivity. Qed.
