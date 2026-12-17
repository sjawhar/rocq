(* Row F195 (pk) of misc/statement_report_functor.sh, in the library
   T.ScopeTwo: one module, O1.K.N, asked about from two terms. u, inside K
   (sealed by KT in Outer's body), was typed against N's own type NT, whose
   g rests on ax; t, in Outer's body outside K, was typed against KT's N, of
   type NT2, whose g is fun n => n. The report names T.ScopeTwo.ax, which u
   rests on, where Print Assumptions is closed (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type NT. Definition g : nat -> nat := fun n => (fun _ : nat => n) ax. End NT.
Module Type NT2. Definition g : nat -> nat := fun n => n. End NT2.
Module Type KT. Declare Module N : NT2. Parameter u : nat. End KT.
Module Type TS. Declare Module K : KT. Parameter t : nat. End TS.
Module Outer (Y : T0) : TS.
  Module K : KT.
    Module N : NT. Definition g : nat -> nat := fun n => (fun _ : nat => n) ax. End N.
    Definition u : nat := N.g 0.
  End K.
  Definition t : nat := K.u + K.N.g 0.
End Outer.
Module O1 := Outer A.
Definition pk := O1.t.
Print Assumptions pk.
