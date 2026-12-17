(* thmq through Sa.q, Sa := Ga Z, with Ga : FUN := F2a Z, an ascribed
   partial application of F2a, whose q rests on its axiom a. The walk reads
   F2a's body, so the report names the axiom Sa.a, which the config does not
   permit, and no field of FUN. *)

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
Module F2a (Y : FT) (X : FT) : ST. Axiom a : nat. Definition q := a. End F2a.
Module Ga : FUN := F2a Z.
Module Sa := Ga Z.

Theorem thmc : exists n : nat, n = n.
Proof. exists 0. reflexivity. Qed.

Theorem thmq : exists n : nat, n = n.
Proof. exists Sa.q. reflexivity. Qed.
