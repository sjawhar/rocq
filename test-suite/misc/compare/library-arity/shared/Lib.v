(* A library root of the image that declares an inductive whose user arity
   names the library's axiom lax, which its reduced arity does not; lv
   matches on lmkw. A library's module is read as at the base, so the
   closure does not walk mind_user_arity for an inductive of a library the
   answer cannot write. *)

Axiom lax : nat.

Inductive lw : (fun _ : nat => Set) lax := lmkw : lw.

Definition lv : nat := match lmkw with lmkw => 0 end.
