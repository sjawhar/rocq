(* Applications of a functor ascribed a functor type: the alias
   Gf : FUN := Ou.Sub.FF and the partial application Gq : FUN := F2c Z. The
   kernel records the alias or the application as the functor's
   implementation, and Print Assumptions follows it. A functor ascribed a
   type is no sealed owner, so the walk reads the body that the expression
   reaches, Ou's FF or F2c, neither under a sealed module, and no field of
   FUN is named. The config permits nothing. The honest answer proves thmc
   through S.q, S := Gf Z, and thmq through Sq.q, Sq := Gq Z, both closed.
   bad-partial-axiom proves thmq through an ascribed partial application of
   a functor whose q rests on an axiom, which is named. *)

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
Proof.
Admitted.

Theorem thmq : exists n : nat, n = n.
Proof.
Admitted.
