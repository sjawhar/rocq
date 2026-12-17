(* The honest answer: thmc through S.q and thmq through Sq.q, each read in
   the body that the ascribed functor's expression reaches, q := 0. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Ou.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ou.
Module Type FUN (X : FT). Parameter q : nat. End FUN.
Module Gf : FUN := Ou.Sub.FF.
Module S := Gf Z.
Module F2c (Y : FT) (X : FT) : ST. Definition q := 0. End F2c.
Module Gq : FUN := F2c Z.
Module Sq := Gq Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists S.q. reflexivity. Qed.

Theorem thmq : exists n : nat, n = n.
Proof. exists Sq.q. reflexivity. Qed.
