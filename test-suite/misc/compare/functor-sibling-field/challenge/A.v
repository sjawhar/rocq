(* A sealed module reached through a functor application holds a permitted,
   task-declared constant beside a field whose implementation rests on an
   axiom the config does not permit. M := F Z, where the sealed F (X : FT) :
   GT defines good from the axiom ga of its module GoodImpl and bad from the
   axiom ba of its module BadImpl, which GT hides. The config permits
   Top.A.M.good alone. *)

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
Proof.
Admitted.
