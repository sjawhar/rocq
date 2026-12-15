(* Rows F626 to F629, F635 to F638 and F644 of
   misc/statement_report_functor.sh: an application written in a declared
   module's type (DA.Sub : MTA := Id P.Sub0 and DB.Sub := F P.Sub0) with
   sealed held aliases below Sub. Neither MTA's typed manifests
   (InF : IT := P.Sub0.InF) nor DTB's application Sub := F P.Sub0 binds
   an implementation of DTA or DTB (coqc accepts an implementation that
   gives Sub another argument), so each row names the parameter its
   declared type gives (DA.Sub.InF.y, DA.Sub.InC.y, DB.Sub.InF.y and
   DB.Sub.InC.y, F626 to F629) beside what the manifest reaches, where
   Print Assumptions, which follows the manifests to P0.Sub0, is closed.
   F635 to F638 read Z.y through X := DA.Sub.InF and XB := DB.Sub.InF,
   and through the sealed XS : IT := DA.Sub.InF and XBS : IT := DB.Sub.InF:
   F637 and F638 name DA.Sub.InF.Z.y and DB.Sub.InF.Z.y. DB.Sub, an
   application of F with a body that the kernel does not check, is a copy
   of DTB's Sub, and its walk reads that application; DA.Sub's walk reads
   its identity application Id P.Sub0 too, which the base reads through
   (architect, 3d50d31a). So the held chains of XS and XBS pass through
   neither, and F635 and F636 name XS.Z.y and XBS.Z.y, their own
   parameters (F635 named DA.Sub.InF.Z.y at 3e9c209a, whose walk of DA.Sub
   took no step). F644 reads y through the sealed C : IZ := B.Z, with
   B := IdT DA.Sub.InF: the walk of C takes 12 steps, its declared lookup of
   DA.Sub.InF reading no identity application that DA's type writes (an
   unchecked one decides no module below it). The base's reading of C
   applies IdT, so C.y, whose reading passes DA's unchecked manifests, is
   the parameter they declare, one declaration with DA.Sub.InF.Z.y, and the
   report names it C.y, the first of its canonical names. *)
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
