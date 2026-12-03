(* The answer's alias N := Img.Lib.O21 of a library seal whose
   implementation holds the library's application RG := G21 Z, where G21's
   body gives A.x the axiom ax, and the sealed C : S21 := RG.A. thm is a
   correct proof whose term names N.y. The alias is the answer's, so the
   closure walks O21's implementation whole; inside that walk the library's
   application RG is read as at the base, so the walk names C.x as the
   environment declares it, Img.Lib.O21.C.x, and never ax. The config permits
   Img.Lib.O21.C.x for thm21 and not for thm, so thm fails naming it alone. *)

Require Img.Lib.

Module N := Img.Lib.O21.

Theorem thm : exists n : nat, n = n.
Proof.
  exists N.y. reflexivity.
Qed.

Theorem thm21 : exists n : nat, n = n.
Proof.
  exists Img.Lib.O21.y. reflexivity.
Qed.
