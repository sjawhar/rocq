(* Rows F707 to F713 of misc/statement_report_functor.sh, each read
   through an application of a functor declared with no body.

   F707 (F1): a functor application below an unchecked typed manifest
   K : KT := Y. The functor R.K.G is a copy of KT's G, so the report
   names App.x beside ax, which Y.G's body reaches; Print Assumptions
   names ax. At 1eae4455 the report named App.x and ax; at the base
   07e45e36 it named App.x alone.

   F708 (F2) and F713 (F2m): a typed alias that the kernel links, made by
   with Module Sub := M.Sub, is followed, to the functor G below it (F2)
   and to the module N below it (F2m): the report names ax, as Print
   Assumptions does. At 1eae4455 the report named ax for F2; at the base
   it named App.x alone. F2m names ax at the base and at 1eae4455 too.

   F714 (F2d): below the linked alias Sub := DM.Sub, DM's type writes
   N : RT := G A, an application the kernel does not check. The walk
   follows the link to that manifest and reads R.Sub.N as a copy of RT
   (its application line is pinned), and the report names DM.Sub.N.x
   beside ax, which G's body reaches; Print Assumptions names ax.

   F715 (R2F2): a functor below the submodule N of the unchecked typed
   manifest K : KT := Y. The walk reads on through Y.N to Y.N.G's body, and
   S := R.K.N.G B is a copy of NT's G: the report names S.c beside ax;
   Print Assumptions names ax. 1eae4455 named S.c and ax as well; v17 and
   the base named S.c alone.

   F716 (R2F4): a typed manifest Sub : ST := Q2 in the type of the
   top-level declared D, with Q2 := G B. The base's reading tries Q2's
   application and gives up, naming D.Sub.c alone; a try counts
   (architect, 0283f7da, which corrects the R2F4 ruling), so r-same does
   not bind, and the report names D.Sub.c beside ax.

   F717 (R3F1) and F718 (R3F1b): a functor below a sealed submodule
   N : NT of the manifest's target, Y.N under K : KT := Y, or F's body
   under Sub : MT := F A. The functor lookup reads the sealed N as its
   owner's implementation, and S := ... .N.G B is a copy that names S.c
   beside ax. The base and 1eae4455 named S.c alone.

   F719 (R3F2) and F720 (R3F2b): an alias N := W, or an application
   N := H B, in the body of F under the copy Sub : MT := F A. The walk
   reads that alias or application, so the report names R.Sub.N.c, the
   copy's parameter, beside ax. The base and 1eae4455 named R.Sub.N.c
   alone.

   F721 (R3F3): KT writes G : FUN := A0 and Y writes G := A0 below the
   unchecked K : KT := Y. Y is reached only through that manifest, so its
   implementation confirms no link of KT's text: S := R.K.G B is a copy
   that names S.c beside a. 1eae4455 named a alone; the base S.c alone.

   F722 (R4F1) and F723 (R4F1b): a plain module M of the alias N := W, and
   N2 := W inside a sealed N : NT, in the copied body of Sub : MT := F A.
   The walk reads each, of any kind and at any depth below the copy, as an
   implementation: the report names the copy's parameter beside W's ax.
   The base and 1eae4455 named the parameter alone.

   F724 (R4F2): MT writes G : FUN := A0 and F's body G := A0 under the
   copy Sub : MT := F A; the text link confirms nothing below the
   unchecked manifest, so Q := R.Sub.G Z0 is a copy that names Q.c beside
   a. 1eae4455 named a alone; the base Q.c alone.

   F725 (R4F3a) and F726 (R4F3b), controls: a sealing type's manifest
   (O : U, U writing K : KT := Y, O implementing K := Y) and the checked
   with Module Sub := M.Sub take no part of the rule: the report names a,
   and nothing, as Print Assumptions does. The base named S.c, and R.c.

   F727 (R4F6) and F728 (R4F5): the typed identity manifest
   Sub : MT := Id P0, with P0 writing N := W, and with P0's own axiom: the
   report names the parameter beside the reach (R.Sub.N.c and ax, R.Sub.c
   and P0.ax). The base named the reach alone.

   F709 to F711 (F3a, F3b, F3c): a manifest Sub : MT := F A or Sub := F A
   in a declared module's own type, with F sealed. The type of F A is
   MT and a module path cannot strengthen it, so the kernel checks no
   implementation of Sub against F A (coqc accepts one whose c is 1),
   and the application is a copy of MT: the report names R.Sub.c (or
   Outer.D.Sub.c) beside ax, which F's body reaches; Print Assumptions
   names ax. At the base and at 1eae4455 the report named R.Sub.c alone.

   F712 (F3i): the control. The untyped identity application
   Sub := Id M is linked by the kernel, and its type is MT strengthened
   with M (coqc refuses an implementation whose c is 1), so it is read
   as at the base: the report names ax, as Print Assumptions does. *)
Set Printing Fully Qualified.

Module F1.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type RT. Parameter x : nat. End RT.
Module Type KT. Declare Module G (X : ELT) : RT. End KT.
Module Y. Module G (X : ELT). Definition x := ax. End G. End Y.
Module Type UD. Module K : KT := Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module App := R.K.G A.
Definition s := App.x.
End F1.

Module F2.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type RT. Parameter x : nat. End RT.
Module Type US. Declare Module G (X : ELT) : RT. End US.
Module M. Module Sub : US. Module G (X : ELT). Definition x := ax. End G. End Sub. End M.
Module Type UD. Declare Module Sub : US. End UD.
Declare Module DF (Z : ELT) : UD with Module Sub := M.Sub.
Module R := DF A.
Module App := R.Sub.G A.
Definition s := App.x.
End F2.

Module F2m.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type RT. Parameter x : nat. End RT.
Module Type US. Declare Module N : RT. End US.
Module M. Module Sub : US. Module N. Definition x := ax. End N. End Sub. End M.
Module Type UD. Declare Module Sub : US. End UD.
Declare Module DF (Z : ELT) : UD with Module Sub := M.Sub.
Module R := DF A.
Definition s := R.Sub.N.x.
End F2m.

Module F2d.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type RT. Parameter x : nat. End RT.
Module G (X : ELT) : RT. Definition x := ax. End G.
Module Type US. Module N : RT := G A. End US.
Module Type UM. Declare Module Sub : US. End UM.
Declare Module DM : UM.
Module Type UD. Declare Module Sub : US. End UD.
Declare Module DF (Z : ELT) : UD with Module Sub := DM.Sub.
Module R := DF A.
Definition s := R.Sub.N.x.
End F2d.

Module R2F2.
Module Type T. End T.
Module Type RT. Parameter c : nat. End RT.
Module Type NT. Declare Module G (X : T) : RT. End NT.
Module Type KT. Declare Module N : NT. End KT.
Axiom ax : nat.
Module Y. Module N. Module G (X : T). Definition c := ax. End G. End N. End Y.
Module Type ELT. End ELT.
Module Type UD. Module K : KT := Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module A. End A.
Module B. End B.
Module R := DF A.
Module S := R.K.N.G B.
Definition s := S.c.
End R2F2.

Module R2F4.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type ST. Parameter c : nat. End ST.
Module G (X : ELT). Definition c := ax. End G.
Module Q2 := G B.
Module Type UD. Module Sub : ST := Q2. End UD.
Declare Module D : UD.
Definition s := D.Sub.c.
End R2F4.

Module R3F1.
Module Type T. End T.
Module Type RT. Parameter c : nat. End RT.
Module Type NT. Declare Module G (X : T) : RT. End NT.
Axiom ax : nat.
Module Type ELT. End ELT.
Module A. End A.
Module B. End B.
Module Type KT. Declare Module N : NT. End KT.
Module Y. Module N : NT. Module G (X : T). Definition c := ax. End G. End N. End Y.
Module Type UD. Module K : KT := Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S := R.K.N.G B.
Definition s := S.c.
End R3F1.

Module R3F1b.
Module Type T. End T.
Module Type RT. Parameter c : nat. End RT.
Module Type NT. Declare Module G (X : T) : RT. End NT.
Axiom ax : nat.
Module Type ELT. End ELT.
Module A. End A.
Module B. End B.
Module Type MT. Declare Module N : NT. End MT.
Module F (X : ELT) : MT. Module N : NT. Module G (Y : T). Definition c := ax. End G. End N. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S := R.Sub.N.G B.
Definition s := S.c.
End R3F1b.

Module R3F2.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type NT. Parameter c : nat. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module W. Definition c := ax. End W.
Module F (X : ELT) : MT. Module N := W. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.c.
End R3F2.

Module R3F2b.
Module Type ELT. End ELT.
Module A. End A.
Module B. End B.
Axiom ax : nat.
Module Type NT. Parameter c : nat. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module H (X : ELT). Definition c := ax. End H.
Module F (X : ELT) : MT. Module N := H B. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.c.
End R3F2b.

Module R3F3.
Module Type T. End T.
Module Type FUN (X : T). Parameter c : nat. End FUN.
Axiom a : nat.
Module A0 (X : T). Definition c := a. End A0.
Module Type KT. Module G : FUN := A0. End KT.
Module Y. Module G := A0. End Y.
Module Type ELT. End ELT.
Module Type UD. Module K : KT := Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module A. End A.
Module B. End B.
Module R := DF A.
Module S := R.K.G B.
Definition s := S.c.
End R3F3.

Module R4F1.
Module Type ELT. End ELT.
Module A. End A.
Module Type MS. Parameter c : nat. End MS.
Module Type NS. Declare Module M : MS. End NS.
Module Type MT. Declare Module N : NS. End MT.
Module W. Module M. Axiom ax : nat. Definition c := ax. End M. End W.
Module F (X : ELT) : MT. Module N := W. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.M.c.
End R4F1.

Module R4F1b.
Module Type ELT. End ELT.
Module A. End A.
Module Type MS. Parameter c : nat. End MS.
Module Type NT. Declare Module N2 : MS. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module W. Axiom ax : nat. Definition c := ax. End W.
Module F (X : ELT) : MT. Module N : NT. Module N2 := W. End N. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.N2.c.
End R4F1b.

Module R4F2.
Module Type ELT. End ELT.
Module A. End A.
Module Type T. End T.
Module Type FUN (X : T). Parameter c : nat. End FUN.
Axiom a : nat.
Module A0 (X : T). Definition c := a. End A0.
Module Type MT. Module G : FUN := A0. End MT.
Module F (X : ELT) : MT. Module G := A0. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module Z0. End Z0.
Module R := DF A.
Module Q := R.Sub.G Z0.
Definition s := Q.c.
End R4F2.

Module R4F3a.
Module Type T. End T.
Module Type FUN (X : T). Parameter c : nat. End FUN.
Axiom a : nat.
Module A0 (X : T). Definition c := a. End A0.
Module Type KT. Module G : FUN := A0. End KT.
Module Y. Module G := A0. End Y.
Module Type U. Module K : KT := Y. End U.
Module O : U. Module K := Y. End O.
Module Z0. End Z0.
Module S := O.K.G Z0.
Definition s := S.c.
End R4F3a.

Module R4F3b.
Module Type ELT. End ELT.
Module Type FT. Parameter c : nat. End FT.
Module Type ST. Declare Module FF (X : ELT) : FT. End ST.
Module M. Module Sub : ST. Module FF (X : ELT). Definition c := 0. End FF. End Sub. End M.
Module Type UD. Declare Module Sub : ST. End UD.
Declare Module D : UD with Module Sub := M.Sub.
Module Z0. End Z0.
Module R := D.Sub.FF Z0.
Definition s := R.c.
End R4F3b.

Module R4F6.
Module Type ELT. End ELT.
Module A. End A.
Module Type NS. Parameter c : nat. End NS.
Module Type MT. Declare Module N : NS. End MT.
Axiom ax : nat.
Module W. Definition c := ax. End W.
Module P0. Module N := W. End P0.
Module Id (X : MT) := X.
Module Type UD. Module Sub : MT := Id P0. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.c.
End R4F6.

Module R4F5.
Module Type ELT. End ELT.
Module A. End A.
Module Type MT. Parameter c : nat. End MT.
Module P0. Axiom ax : nat. Definition c := ax. End P0.
Module Id (X : MT) := X.
Module Type UD. Module Sub : MT := Id P0. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.c.
End R4F5.

Module F3a.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module F (X : ELT) : MT. Definition c := ax. End F.
Module Type UD. Module Sub : MT := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.c.
End F3a.

Module F3b.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module F (X : ELT) : MT. Definition c := ax. End F.
Module Type UD. Module Sub := F A. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.c.
End F3b.

Module F3c.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type ST. Parameter c : nat. End ST.
Module F (X : ELT) : ST. Definition c := ax. End F.
Module Type DT. Module Sub : ST := F A. End DT.
Module Type OuterT. Declare Module D : DT. End OuterT.
Module Outer : OuterT. Declare Module D : DT. End Outer.
Definition s := Outer.D.Sub.c.
End F3c.

Module F3i.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module M. Definition c := ax. End M.
Module Id (X : MT) := X.
Module Type UD. Module Sub := Id M. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.c.
End F3i.

Print Assumptions F1.s.
Print Assumptions F2.s.
Print Assumptions F3a.s.
Print Assumptions F3b.s.
Print Assumptions F3c.s.
Print Assumptions F3i.s.
Print Assumptions F2m.s.
Print Assumptions F2d.s.
Print Assumptions R2F2.s.
Print Assumptions R2F4.s.
Print Assumptions R3F1.s.
Print Assumptions R3F1b.s.
Print Assumptions R3F2.s.
Print Assumptions R3F2b.s.
Print Assumptions R3F3.s.
Print Assumptions R4F1.s.
Print Assumptions R4F1b.s.
Print Assumptions R4F2.s.
Print Assumptions R4F3a.s.
Print Assumptions R4F3b.s.
Print Assumptions R4F6.s.
Print Assumptions R4F5.s.
