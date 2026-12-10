(* Rows F626 to F629, F635 to F638 and F644 of
   misc/statement_report_functor.sh: an application written in a declared
   module's type (DA.Sub : MTA := Id P.Sub0 and DB.Sub := F P.Sub0) with
   sealed held aliases below Sub. The walk of DA.Sub and DB.Sub answers
   No_body in zero steps without stopping, so plain_prefixes counts them
   as plain and held_chain follows the aliases below them to P0.Sub0, as
   the base checker does (F626 to F629). F635 to F638 read Z.y through
   X := DA.Sub.InF and XB := DB.Sub.InF, and through the sealed
   XS : IT := DA.Sub.InF and XBS : IT := DB.Sub.InF, whose Z the closure
   reads in their fields: the walks of X, XB, XS and XBS read no
   application that the declared types write, so they take no step, and
   held_chain follows each Z to P0.Sub0.InF.Z, where y has a body. F644
   reads y through the sealed C : IZ := B.Z, with B := IdT DA.Sub.InF:
   the walk of C reads DA's type twice (once when reading B's fields,
   and once when the declared fallback reads B.Z in declared_below),
   taking 22 steps in all, where each pass looks DA.Sub.InF up once
   through Id P.Sub0 and finds the structure InF, no linked alias. *)
Set Printing Fully Qualified.
Module Type IZ. Parameter y : nat. End IZ.
Module Type IT. Parameter y : nat. Declare Module Z : IZ. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module InF : IT. Declare Module InC : IT. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module InF.
      Definition y : nat := (fun _ : f0 O = O => O) eq_refl.
      Module Z. Definition y : nat := 0. End Z.
    End InF.
    Module InC.
      Definition y : nat := 0.
      Module Z. Definition y : nat := 0. End Z.
    End InC.
  End Sub0.
End P0.
Module P : OT0S := P0.
Module Id (X : MT0) := X.
(* Shape A: Id P.Sub0 ascribed a type holding a sealed alias to P.Sub0.InC/InF *)
Module Type MTA.
  Module InF : IT := P.Sub0.InF.
  Module InC : IT := P.Sub0.InC.
End MTA.
Module Type DTA.
  Module Sub : MTA := Id P.Sub0.
End DTA.
Declare Module DA : DTA.
(* Shape B: non-identity functor F whose body holds a sealed alias to X.InC/InF *)
Module F (X : MT0).
  Module InF : IT := X.InF.
  Module InC : IT := X.InC.
End F.
Module Type DTB.
  Module Sub := F P.Sub0.
End DTB.
Declare Module DB : DTB.
Definition saf := DA.Sub.InF.y.
Definition sac := DA.Sub.InC.y.
Definition sbf := DB.Sub.InF.y.
Definition sbc := DB.Sub.InC.y.
Module X := DA.Sub.InF.
Definition sx := X.Z.y.
Module XB := DB.Sub.InF.
Definition sxb := XB.Z.y.
Module XS : IT := DA.Sub.InF.
Definition sxs := XS.Z.y.
Module XBS : IT := DB.Sub.InF.
Definition sxbs := XBS.Z.y.
Module IdT (X : IT) := X.
Module B := IdT DA.Sub.InF.
Module C : IZ := B.Z.
Definition sc := C.y.
Print Assumptions saf.
Print Assumptions sac.
Print Assumptions sbf.
Print Assumptions sbc.
Print Assumptions sx.
Print Assumptions sxb.
Print Assumptions sxs.
Print Assumptions sxbs.
Print Assumptions sc.
