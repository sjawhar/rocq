(* Rows F131 (fj) and F132 (fk) of misc/statement_report_functor.sh, in
   the library T.PInd: inductives whose constructor's type reads a field
   that the argument's type defines as 0, while the argument's
   implementation of it reads the axiom ax. F131: the argument Mj's own
   inductive J, which Fj's body names, sealed Rj : T1s := Fj Mj; Fj's body
   was typed against TJ0, so J is read as Mj's public declaration gives it,
   with TJ's x. F132: the inductive K of Fk's body, whose constructor reads
   its parameter's x, sealed Rk : T1s := Fk Mm; K is read in the
   application's body, and Mm.x as Mm's public declaration gives it. Both
   reports are closed, as Print Assumptions is. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type TM. Definition x : nat := 0. End TM.
Module Mm : TM. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End Mm.
Module Type T1s. Parameter p : Set. End T1s.
Module Fk (A : T0). Inductive K : Set := mkK : (fun _ : nat => nat) A.x -> K. Definition p := K. End Fk.
Module Rk : T1s := Fk Mm.
Definition fk := (fun _ : Set => 0) Rk.p.
Print Assumptions fk.
Module Type TJ0. Parameter x : nat. Inductive J : Set := mkJ : (fun _ : nat => nat) x -> J. End TJ0.
Module Type TJ. Definition x : nat := 0. Inductive J : Set := mkJ : (fun _ : nat => nat) x -> J. End TJ.
Module Mj : TJ. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. Inductive J : Set := mkJ : (fun _ : nat => nat) x -> J. End Mj.
Module Fj (A : TJ0). Definition p := A.J. End Fj.
Module Rj : T1s := Fj Mj.
Definition fj := (fun _ : Set => 0) Rj.p.
Print Assumptions fj.
