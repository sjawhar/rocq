(* Row F684: SealOut.v's shape read through a functor parameter typed by
   OuterT, GO := G Outer, whose q reads A.D.Sub.In.y; the report names
   Outer.D.Sub.In.y, while Print Assumptions finds q closed. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT. Declare Module In : IT. End MT.
Module P0. Module In. Definition y : nat := 0. End In. End P0.
Module P : MT := P0.
Module Id (X : MT) := X.
Module Type ST. Module In : IT := P.In. End ST.
Module Type DT. Module Sub : ST := Id P. End DT.
Module Type OuterT. Declare Module D : DT. End OuterT.
Module Outer : OuterT. Declare Module D : DT. Definition extra : nat := 0. End Outer.
Module G (A : OuterT). Definition q : nat := A.D.Sub.In.y. End G.
Module GO := G Outer.
Definition q : nat := GO.q.
Print Assumptions q.
