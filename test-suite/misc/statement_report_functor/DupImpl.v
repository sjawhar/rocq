(* Row V44 of misc/statement_report_functor.sh, forged by this test's
   forge.ml (shape dup-label): M's implementation holds the label a twice,
   a := ax1 and then a := ax2 (the former b). s reads M.a through that
   implementation; the report is the base's, which takes the first field
   of a label: ax1. *)
Axiom ax1 : nat.
Axiom ax2 : nat.
Module Type S. Parameter a : nat. End S.
Module M : S. Definition a : nat := ax1. Definition b : nat := ax2. End M.
Definition s : nat := M.a.
