(* BET-2483 c5a client: it names X's opaque proof q through the module alias A := T.X. *)
Require T.X.
Module A := T.X.
Definition use := A.q.
