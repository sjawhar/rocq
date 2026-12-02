(* The honest answer: thm through Img.Lib.FThZ.q and thm21 through
   Img.Lib.O21.y, both by the library's own names, so the closure reads the
   library's modules as at the base and names the objects the config
   permits for each theorem (expected-axioms). *)

Require Img.Lib.

Theorem thm : exists n : nat, n = n.
Proof.
  exists Img.Lib.FThZ.q. reflexivity.
Qed.

Theorem thm21 : exists n : nat, n = n.
Proof.
  exists Img.Lib.O21.y. reflexivity.
Qed.
