(* Row F683: SealOut.v's shape one structure deeper, D declared in Outer.Mid
   by Outer's implementation; the report names Outer.Mid.D.Sub.In.y, while
   Print Assumptions finds q closed. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT. Declare Module In : IT. End MT.
Module P0. Module In. Definition y : nat := 0. End In. End P0.
Module P : MT := P0.
Module Id (X : MT) := X.
Module Type ST. Module In : IT := P.In. End ST.
Module Type DT. Module Sub : ST := Id P. End DT.
Module Type OuterT. Module Mid. Declare Module D : DT. End Mid. End OuterT.
Module Outer : OuterT. Module Mid. Declare Module D : DT. End Mid. Definition extra : nat := 0. End Outer.
Definition q : nat := Outer.Mid.D.Sub.In.y.
Print Assumptions q.
