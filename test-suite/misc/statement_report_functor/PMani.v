(* Rows F102 (fu) and F103 (fs) of misc/statement_report_functor.sh, in
   the library T.PMani: PBody.v's argument Mm under Gd1, a functor declared
   with Declare Module whose p's type reads A.x. The type of p rests on
   Mm.x as Mm's public declaration gives it, the definition 0, not on
   Mm's implementation, which reads the axiom ax: the report names the
   parameter alone, as Print Assumptions does, T.PMani.Ru.p for the
   unsealed Ru := Gd1 Mm (F102) and T.PMani.Rs.p for the sealed
   Rs : T1 := Gd1 Mm (F103). fm reads Mm.x directly. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type FG1 (A : T0). Parameter p : (fun _ : nat => nat) A.x. End FG1.
Declare Module Gd1 : FG1.
Module Type T1. Parameter p : nat. End T1.
Module Type TM. Definition x : nat := 0. End TM.
Module Mm : TM. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End Mm.
Module Ru := Gd1 Mm.
Definition fu := Ru.p.
Print Assumptions fu.
Module Rs : T1 := Gd1 Mm.
Definition fs := Rs.p.
Print Assumptions fs.
Definition fm := Mm.x.
Print Assumptions fm.
