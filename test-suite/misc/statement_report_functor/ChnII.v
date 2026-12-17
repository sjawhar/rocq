(* Chain through two identity applications, to exercise resolve_path's chain
   loop. As F210 (S4_2465020), but the argument is M1b.Sub0 where
   M1b := Id1 M1 and M1 := Id1 M0: the field is reached under a name whose
   module path M4.M1b.Sub0 the kernel strengthens to M4.M1.Sub0 (one idapp
   level, fresh canonical), which strengthens to M4.M0.Sub0 (the second). The
   report should name the one declaration once, under the target
   M4.M0.Sub0.x0, by resolving BOTH links; a one-link resolution stops at
   M4.M1.Sub0 and names it twice. Print Assumptions names it under the arg's
   outermost name. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Id1 (X1 : MTS0) := X1.
Module Type FG3 (A3 : MT0). Parameter p3 : (fun _ : nat => nat) A3.x0. End FG3.
Declare Module Gd3 : FG3.
Module Type MT3. Parameter p3 : nat. End MT3.
Module Type MT4. Declare Module Sub4 : MT3. End MT4.
Module M4.
  Module Hid4.
    Axiom ax4 : nat.
    Definition h4 := ax4 + 0.
  End Hid4.
  Declare Module M0 : MTS0.
  Module M1 : MTS0 := Id1 M0.
  Module M1b : MTS0 := Id1 M1.
  Module M2 := M1b.Sub0.
  Module Sub4 := Gd3 M2.
End M4.
Definition s := M4.Sub4.p3.
Print Assumptions s.
