(* Row F211 (s) of misc/statement_report_functor.sh, in the library
   T.S4_15741362: the shape S4_15741362 of the generated comparison
   (gen_shapes.py, depth 4). The sealed M3 : MT3 holds M1 := Id1 M0 for the
   declared M0 and Sub3 : MT2 := F2 Gd2 M1, and M4 : MT3 := M3 is an alias of
   M3. s := M4.Sub3.x2 reads, through F2's and Gd2's parameters, the field
   that the identity application M1 gives, so the declaration is reached under
   two names an identity application links, M3.M1.Sub0.x0 and its target
   M3.M0.Sub0.x0. The report names it once, under the target
   T.S4_15741362.M3.M0.Sub0.x0, with T.S4_15741362.M4.Sub3.R2.p2, where Print
   Assumptions names it under the outer alias M4, T.S4_15741362.M4.M1.Sub0.x0,
   as on F37. The second link reaches the field under the identity
   application's own canonical name, which the kernel does not resolve to its
   target, so resolving aliases and identity applications, not the kernel's
   canonical name, tells the two names are one. *)
Set Printing Fully Qualified.
Module Type MT0. Parameter x0 : nat. End MT0.
Module Type MTS0. Declare Module Sub0 : MT0. End MTS0.
Module Id1 (X1 : MTS0) := X1.
Module Type FG2 (A2 : MTS0). Parameter p2 : (fun _ : nat => nat) A2.Sub0.x0. End FG2.
Declare Module Gd2 : FG2.
Module Type MT2. Parameter x2 : nat. End MT2.
Module F2 (G2 : FG2) (X2 : MTS0).
  Module R2 := G2 X2.
  Definition x2 := R2.p2.
End F2.
Module Type MT3. Declare Module Sub3 : MT2. End MT3.
Module M3 : MT3.
  Module Hid3.
    Axiom ax3 : nat.
    Definition h3 := ax3 + 0.
  End Hid3.
  Declare Module M0 : MTS0.
  Module M1 := Id1 M0.
  Module Sub3 : MT2 := F2 Gd2 M1.
End M3.
Module M4 : MT3 := M3.
Definition s := M4.Sub3.x2.
Print Assumptions s.
