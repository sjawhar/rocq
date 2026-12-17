(* Row F130 (fo) of misc/statement_report_functor.sh, in the library
   T.POpq: PBody.v's F101 with the argument's type TO giving x an opaque
   body, while Mo's implementation of x is the axiom ax. Fo's body was typed
   against T0, so it rests on Mo.x as Mo's public declaration gives it,
   opaque or not: the report is closed, as Print Assumptions is. *)
Set Printing Fully Qualified.
Module Type T0. Parameter x : nat. End T0.
Module Type T1. Parameter p : nat. End T1.
Module Type TO. Lemma x : nat. Proof. exact 0. Qed. End TO.
Module Mo : TO. Axiom ax : nat. Definition x := ax. End Mo.
Module Fo (A : T0). Definition p := A.x. End Fo.
Module Ro : T1 := Fo Mo.
Definition fo := Ro.p.
Print Assumptions fo.
