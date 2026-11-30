(* A module declared with Declare Module: it has the signature S and no
   implementation, so f and f_spec are assumptions, and the config permits
   f_spec. An answer that implements D chooses what f is, behind the same
   signature, which is all the environment holds of D
   (dispatch://BET-2000). *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Declare Module D : S.

Theorem main_d : forall n : nat, D.f n = n + n + 1.
Proof.
Admitted.
