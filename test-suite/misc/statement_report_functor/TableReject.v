(* Row Y12 of misc/statement_report_functor.sh, compiled with -noinit as
   T.TableReject, then forged by this directory's forge.ml (shape
   table_reject): Two.v's forged delta resolvers (M mapped to Q := N.FF Z,
   N mapped to P := M.Id2 Tm), with N.FF unsealed and holding
   R := Mz.Id2 Tv; the same forged entry on the structure Mz, which holds
   the functor Id2, mapping Mz to Zz := Ida C.S, where Ida is ascribed so
   that Zz has no kernel link to C.S; and the ascribed alias X : HX := X0 in
   the type of the declared module D made X := Q.R.V, keeping X's type and
   resolver. What row Y12 asserts, and the path its library is built for,
   are in its header in misc/statement_report_functor.sh. *)
Inductive unit : Set := tt.
Module Type UT. Parameter d : unit. End UT.
Module Type ST2. Declare Module U : UT. End ST2.
Module Type HX. Declare Module S : ST2. End HX.
Module X0. Module S. Module U. Axiom d : unit. End U. End S. End X0.
Module Type DT. Module X : HX := X0. End DT.
Declare Module D : DT.
Module C := D.X.
Module Ida (B : ST2) : ST2 := B.
Module Zz := Ida C.S.
Module Type FT. Parameter p : unit. End FT.
Module Type FT2. Parameter p : unit. Declare Module V : UT. End FT2.
Module Z : FT. Definition p := tt. End Z.
Module Tm. Definition p := tt. End Tm.
Module Tv. Definition p := tt. Module V. Axiom d : unit. End V. End Tv.
Module M. Module Id2 (X : FT) : FT := X. End M.
Module Mz. Module Id2 (X : FT2) : FT2 := X. End Mz.
Module N. Module FF (Y : FT). Definition q := tt. Module R := Mz.Id2 Tv. End FF. End N.
Module P := M.Id2 Tm.
Module Q := N.FF Z.
Definition read_at : unit := C.S.U.d.
Definition read_ba : unit := Q.R.V.d.
Definition both : unit := (fun (_ _ : unit) => tt) read_at read_ba.
