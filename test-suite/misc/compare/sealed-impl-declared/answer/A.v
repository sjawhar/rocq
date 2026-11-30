(* The honest answer: D stays declared, and main_d is proved from the
   permitted D.f_spec. *)

Module Type S.
  Parameter f : nat -> nat.
  Parameter f_spec : forall n : nat, f n = n + n + 1.
End S.

Declare Module D : S.

Theorem main_d : forall n : nat, D.f n = n + n + 1.
Proof. exact D.f_spec. Qed.
