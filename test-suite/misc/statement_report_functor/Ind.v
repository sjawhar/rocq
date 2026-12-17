(* Row F30 (fi) of misc/statement_report_functor.sh, in the library T.Ind. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FI (X : FT) : ST.
  #[bypass_check(positivity)] Inductive I : Type := mk : (I -> nat) -> I.
  Definition q := match mk (fun _ => 0) with mk _ => 0 end.
End FI.
Module MI := FI Z.
Definition fi := MI.q.
Print Assumptions fi.
