(* Row F106 of misc/statement_report_functor.sh, in the library
   T.S4_23277468: the shape S4_23277468 of the generated comparison
   (gen_shapes.py), below this comment as the generator writes it. The
   unsealed M4 := Gd4 M3 of the functor Gd4 declared with Declare Module,
   over the identity application M3 := Id3 M2 of the sealed M2. p4's type
   reads M3.Sub2.x0, whose public declaration is M2.Sub2.x0: the report
   names the axiom once, as T.S4_23277468.M2.ax2, and the parameter
   T.S4_23277468.M4.p4, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MT2. Declare Module Sub2 : MT0. End MT2.
Module Id3 (X3 : MT2) := X3.
Module Type FG4 (A4 : MT2). Parameter p4 : (fun _ : nat => nat) A4.Sub2.x0. End FG4.
Declare Module Gd4 : FG4.
Module Type MT4. Parameter p4 : nat. End MT4.
Module M2 : MT2.
  Axiom ax2 : nat.
  Definition h2 := ax2 + 0.
  Module M0 : MT0.
    Definition x0 := h2.
  End M0.
  Module Sub2 := M0.
End M2.
Module M3 := Id3 M2.
Module M4 := Gd4 M3.
Definition s := M4.p4.
Print Assumptions s.
