(* Row F172 (pi) of misc/statement_report_functor.sh, in the library
   T.AlIn: in Outer's body, L := K for the body's own unsealed K, whose g is
   0; Outer's type shows L with KT's g := (fun _ => 0) ax. y in Outer's body
   names L.g, which the alias makes K's g: the term was typed inside K's
   implementation, so the report is closed, where Print Assumptions names
   T.AlIn.ax (pinned). This is F51's class from inside: F51's term was typed
   against the public declaration, and the report takes the public body;
   here the term was typed against the implementation, and the report takes
   the implementation. *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type KT. Definition g : nat := (fun _ : nat => 0) ax. End KT.
Module Type OT. Declare Module L : KT. Parameter y : nat. End OT.
Module Outer (Y : T0) : OT.
  Module K. Definition g : nat := 0. End K.
  Module L := K.
  Definition y : nat := L.g.
End Outer.
Module O1 := Outer A.
Definition pi := O1.y.
Print Assumptions pi.
