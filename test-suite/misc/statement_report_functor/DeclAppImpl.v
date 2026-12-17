(* Rows F639 to F643 of misc/statement_report_functor.sh: a linked alias
   In := Q in the body of a functor H, below an application Sub := H A that
   a declared module's type DT writes. F639 and F640 read Z.y through
   M : IT := R.D.Sub.In and MU := R.D.Sub.In, below the implementation
   application R := F A, whose body declares D : DT; F641 through
   M2 : IT := R2.D2.Sub2.Da.Sub.In, below two applications written in
   declared types, Sub2 := K A in DT2 and Sub := H A in the type of K's
   declared Da. The walk has read an application before it asks the
   declared fallback, which then reads the declared applications on and
   finds In := Q, where Z.y has a body. F642 and F643 are the control at
   top level, M0 : IT := D0.Sub.In and MU0 := D0.Sub.In, below no
   implementation application: the walk has taken no step, the declared
   fallback reads no application, and the walk still takes none. *)
Set Printing Fully Qualified.
Module Type E. End E.
Module A. End A.
Module Type IZ. Parameter y : nat. End IZ.
Module Type IT. Declare Module Z : IZ. End IT.
Module Q.
  Module Z. Definition y : nat := 0. End Z.
End Q.
Module H (X : E).
  Module In := Q.
End H.
Module Type DT.
  Module Sub := H A.
End DT.
Module F (X : E).
  Declare Module D : DT.
End F.
Module R := F A.
Module M : IT := R.D.Sub.In.
Definition s := M.Z.y.
Module MU := R.D.Sub.In.
Definition su := MU.Z.y.
Module K (X : E).
  Declare Module Da : DT.
End K.
Module Type DT2.
  Module Sub2 := K A.
End DT2.
Module F2 (X : E).
  Declare Module D2 : DT2.
End F2.
Module R2 := F2 A.
Module M2 : IT := R2.D2.Sub2.Da.Sub.In.
Definition s2 := M2.Z.y.
Declare Module D0 : DT.
Module M0 : IT := D0.Sub.In.
Definition s0 := M0.Z.y.
Module MU0 := D0.Sub.In.
Definition su0 := MU0.Z.y.
Print Assumptions s.
Print Assumptions su.
Print Assumptions s2.
Print Assumptions s0.
Print Assumptions su0.
