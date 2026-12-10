(* Row F105 of misc/statement_report_functor.sh, in the library
   T.S2_0017667: the shape S2_0017667 of the generated comparison
   (gen_shapes.py), below this comment as the generator writes it. The
   unsealed M2 := Gd2 M1 of the functor Gd2 declared with Declare Module,
   over the identity application M1 := Id1 M0. p2's type reads M1.x0,
   whose public declaration is M0.x0: the report names the fixpoint whose
   guard check is bypassed once, as T.S2_0017667.M0.g0, and the parameter
   T.S2_0017667.M2.p2, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Id1 (X1 : MT0) := X1.
Module Type FG2 (A2 : MT0). Parameter p2 : (fun _ : nat => nat) A2.x0. End FG2.
Declare Module Gd2 : FG2.
Module Type MT2. Parameter p2 : nat. End MT2.
Module M0.
  #[bypass_check(guard)] Fixpoint g0 (n : nat) : nat := g0 n.
  Definition x0 := g0 0.
End M0.
Module M1 := Id1 M0.
Module M2 := Gd2 M1.
Definition s := M2.p2.
Print Assumptions s.
