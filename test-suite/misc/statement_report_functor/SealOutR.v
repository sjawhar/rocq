(* Row F685, the other direction of SealOut.v: OuterT's text gives D the type
   DT2, whose Sub is Id Q with y := 0, while Outer's implementation declares
   D : DT, whose Sub is Id P with y an axiom. The walk reads D's own type DT
   through that implementation, as Print Assumptions does, and names the
   axiom, never closing q through OuterT's text. It names it under two
   names, Outer.D.Sub.In.y and P0.In.y (pinned), where Print Assumptions
   prints the first. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT. Declare Module In : IT. End MT.
Module P0. Module In. Axiom y : nat. End In. End P0.
Module Q0. Module In. Definition y : nat := 0. End In. End Q0.
Module P : MT := P0.
Module Q : MT := Q0.
Module Id (X : MT) := X.
Module Type ST. Declare Module In : IT. End ST.
Module Type DT. Module Sub : ST := Id P. End DT.
Module Type DT2. Module Sub : ST := Id Q. End DT2.
Module Type OuterT. Declare Module D : DT2. End OuterT.
Module Outer : OuterT. Declare Module D : DT. Definition extra : nat := 0. End Outer.
Definition q : nat := Outer.D.Sub.In.y.
Print Assumptions q.
