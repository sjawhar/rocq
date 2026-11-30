(* Row F117 of misc/statement_report_functor.sh, in the library
   T.S4_29218047: the shape S4_29218047 of the generated comparison
   (gen_shapes.py), below this comment as the generator writes it. M4 is a
   sealed alias of M3.Sub2, M3 a sealed alias of M2, whose Sub2 := F1 Gd1
   M0 applies the declared Gd1 to M0 in F1's body: the fixpoint whose guard
   check is bypassed, M2.M0.g0, is reached under M3's name and under M2's,
   which name one declaration. The report names it once, under the alias's
   target, unsafe-fixpoint on T.S4_29218047.M2.M0.g0, with the parameter
   T.S4_29218047.M4.R1.p1, where Print Assumptions names the flag under the
   alias, T.S4_29218047.M3.M0.g0, as on F37. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type FG1 (A1 : MT0). Parameter p1 : (fun _ : nat => nat) A1.x0. End FG1.
Declare Module Gd1 : FG1.
Module Type MT1. Parameter x1 : nat. End MT1.
Module F1 (G1 : FG1) (X1 : MT0).
  Module R1 := G1 X1.
  Definition x1 := R1.p1.
End F1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module M2.
  Inductive I2 : Set := c2.
  Module M0.
    #[bypass_check(guard)] Fixpoint g0 (n : nat) : nat := g0 n.
    Definition x0 := g0 0.
  End M0.
  Module Sub2 := F1 Gd1 M0.
End M2.
Module M3 : MT2 := M2.
Module M4 : MT1 := M3.Sub2.
Definition s := M4.x1.
Print Assumptions s.
