(* Row V14 of misc/statement_report_functor.sh, compiled with -noinit as
   T.IdCycle, then forged by this directory's forge.ml (shape idcycle): the
   linked alias X := X0 in the type of the declared module D becomes
   X := R, keeping its type and resolver, where R : S := Id D.X. The walk
   of R applies Id, reaches D.X with no argument left, and reads D.X's own
   expression after the application (Mod_impl.read_reached, through
   Mod_impl.alias_target_at): that alias leads back to R, which the walk is
   reading, a stop. R.x names the sealed parameter T.IdCycle.R.x; z stays
   closed. Each statement alone, both orders and a repeated R.x give the
   same lines. *)
Inductive nat : Set := O.
Definition z : nat := O.
Axiom axA : nat.
Module Type S. Parameter x : nat. End S.
Module X0. Definition x := axA. End X0.
Module Type DT. Module X := X0. End DT.
Declare Module D : DT.
Module Id (Y : S) := Y.
Module R : S := Id D.X.
