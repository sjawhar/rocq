(* Row F682: Outer : OuterT, whose implementation writes Declare Module D : DT;
   DT writes Sub : ST := Id P and ST writes In : IT := P.In. The walk reaches D
   through the implementation of Outer it read, so DT is D's own type.
   Sub := Id P is a manifest of that type written as an application, which
   the kernel does not check: it decides no module below it, so the report
   names the parameter Outer.D.Sub.In.y, while Print Assumptions, which
   follows Id P, finds q closed (the statement fails closed). OuterT's text,
   the environment's entry below the seal Outer, decides nothing
   (SealOutR.v, row F685, gives that text another Sub). From #22's
   SealedOuterReduced. *)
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
Definition q : nat := Outer.D.Sub.In.y.
Print Assumptions q.
