(* A functor entered again with its arguments in another order: in R :=
   Swap PA Za Zb, where Swap (X) (A) (B) := X B A and PA := Swap Fst, Swap's
   body applies PA to B and A, so Swap is entered again with A := Zb and
   B := Za, and Fst's A is Za. When the closure reads the implementation of
   an application, each parameter is bound to the module that the argument
   in its position names where the application is written, read through the
   parameters already bound there. The task states thm; the answers build
   the modules. *)

Theorem thm : exists n : nat, n = n.
Proof.
Admitted.
