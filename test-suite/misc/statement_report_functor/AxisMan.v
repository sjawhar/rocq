(* Rows F729 to F748 of misc/statement_report_functor.sh, from the manifest
   axis of the generator (cases below Print Assumptions at 63b39404's
   successor e1a11009, v28).

   F729 (Iu): an untyped identity application Sub := Id D2.K whose argument
   is a typed manifest K : MT := Y of the declared D2's own type, which the
   kernel does not check; S := R.Sub.G B, R := DF A. The functor below is
   read through Y, and S is a copy of MT's G: the report names S.c beside
   ax, as Print Assumptions names ax. v28 named S.c alone.

   F730 (It): the same with Sub : MT := Id D2.K typed, the functor two
   modules below, read through D : UD with no functor application above
   but S's own. v28 named S.c alone.

   F731 (Ia): Sub : MT := Id Q with Q := Hq B, an application: the copy of
   MT reads Hq's body as Sub's, so the report names R.Sub.c beside ax.
   v28 named R.Sub.c alone.

   F732 (Iy): a typed identity application manifest Sub : MT := Id Y in a
   top-level declared module D, which the kernel does not check (coqc
   accepts an implementation of UD whose Sub is another module). The base
   reads through Id Y, so r-same keeps nothing here (architect, 3d50d31a):
   the report names D.Sub.c, the parameter MT declares, beside ax, and the
   walk prints the application on D.Sub's route, where 3e9c209a printed
   "no body, 0 steps". F733 (Iyc): the same with Y.c := 0; Print
   Assumptions names nothing, and the report names D.Sub.c, failing closed
   where the base passed.

   F734 (R3d): F721's shape (KT writes G : FUN := A0 and Y writes
   G := A0 below the unchecked K : KT := Y) read at the declared D, with no
   application above K: the type of D is a declared module's own type, so
   K is read as a type's text and its link to A0 confirms nothing; S is a
   copy of FUN, and the report names S.c beside a.

   F735 (B1): Sub : MT := Id Q with Q := Q0 and Q0 := Hq B: the identity is
   followed through the alias to the application, whose body is read as
   the copy's, so the report names D.Sub.c beside ax (243ed1c1, 1eae4455
   and the base named D.Sub.c alone, below Print Assumptions).
   F736 (B2): a module D declared in the body of the sealed F (X) : FT,
   whose type UD writes Sub : MT := Y, read at R.D.Sub.c with R := F A: D's
   entries are its own type's, so Sub is the parameter, and R on the path
   is an application, so the report names R.D.Sub.c beside ax (below
   Print Assumptions before).
   F737 (R3): a sealed O : OT holding the declared D : UD, whose type
   writes Sub : MT := Q with Q := Hq B, read at O.D.Sub.N.c: the base's
   reading tries Q's application and gives up, naming O.D.Sub.N.c alone;
   a try counts (architect, 0283f7da), so r-same does not bind, and the
   report names O.D.Sub.N.c beside ax; 243ed1c1 named ax alone.
   F738 (R2): Sub := D2.K, an untyped alias of the unchecked K : MT := Y
   of the declared D2, read at R.Sub.N.c with R := DF A: the reading passes
   that manifest through the link, so the report names the parameter of
   D2's K, under its canonical name D2.K.N.c, beside ax (243ed1c1 named ax
   alone; v42 spelled it R.Sub.N.c).
   F739 (RN): the checked untyped identity Sub := Id Q, Q := Hq B, in the
   result type of DF, with S := R.Sub.G B: the kernel's link decides
   R.Sub, Hq's body gives G a body, and S is no copy: the report names ax
   alone (243ed1c1 named S.c beside it).
   F740 (R1): the typed identity Sub : MT := Id Y in the result type of DF,
   read at R.Sub.N.c with R := DF A: the identity reaches a module, so it
   decides no module below it and R.Sub.N is MT's parameter; the report
   names R.Sub.N.c beside ax (243ed1c1 named ax alone, 1eae4455 both).

   F741 (Rk): the architect's R.k: F's body reads D.Sub.c, D's type writes
   Sub : MT := Y, and the term reads R.k with R := F A. The base's closure
   of R.k reads F A, so r-same does not bind, and the report names
   D.Sub.c beside ax. F742 (RNd2): R.Sub.c below Sub : MT := Y where MT
   defines c := ax: the kernel checks that body in every implementation, so
   c is no parameter, and the report names ax alone. F743 (IdP): Sub : MT
   := Id' Y with Id' (X : MT) := Id X, in a declared D held by a sealed O:
   the identity is followed through Id', and the report names the
   parameter O.D.Sub.N.c beside ax. F744 (IdN): Sub : MT := Y where Y
   writes N := IdN N0, an identity application the kernel links: the base's
   reading of D.Sub.N's fields tries it (walk line "base ... applied a
   functor"), so r-same does not bind (architect, 0283f7da: a try counts),
   and the report names D.Sub.N.c beside ax. F745 (IdAl): C : CT := E
   with E := Id Y and D.Sub.c below Sub : MT := Y2: the base's reading of
   C's fields tries Id Y, so the report names D.Sub.c beside ax and ax2.

   F746 (Ro): the checked untyped identity Sub := Id Y in UD, the type of
   D, which a sealed O : OT declares (Declare Module D : UD in OT), with
   S := O.D.Sub.G B: D's entries in OT's text are its own type's
   (Declared), so the kernel's link of Sub decides, Y's G gives c a body,
   and S is no copy: the report names ax alone (v48 named S.c beside it).

   F747 (LI): D's type writes the linked identity Sub := Id Y and the
   unchecked K : MT := Y2, and the statement reads D.Sub.c and D.K.c. The
   base reads D.Sub.c, an object of a module that the environment holds as
   the application Id Y, so r-same does not bind (architect, 7de731c7),
   and the report names D.K.c beside ax and ax2; the base names ax and ax2
   alone.

   F748 (IdTwice): D's type writes Sub : MT := Id Q with Q := Id Y, the
   functor Id applied twice in one chain, and Y.c := Z.p reaches ax2
   through Z := G B. The chain reaches Y, so Sub is the parameter beside
   what Y.c reaches: the report names D.Sub.c beside ax2 (seventh read,
   finding 1: a chain that remembered Id gave up at its second
   application). *)

Set Printing Fully Qualified.

Module Iu.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Id (X : MT) := X.
Module Y. Module G (W : ELT). Definition c := ax. End G. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub := Id D2.K. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S := R.Sub.G B.
Definition s := S.c.
End Iu.

Module It.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type NT. Declare Module G (W : ELT) : CT. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Module G (W : ELT). Definition c := ax. End G. End N. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub : MT := Id D2.K. End UD.
Declare Module D : UD.
Module S := D.Sub.N.G B.
Definition s := S.c.
End It.

Module Ia.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Definition c := ax. End Hq.
Module Q := Hq B.
Module Type UD. Module Sub : MT := Id Q. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.c.
End Ia.

Module Iy.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Axiom ax : nat.
Module Y. Definition c := ax. End Y.
Module Type UD. Module Sub : MT := Id Y. End UD.
Declare Module D : UD.
Definition s := D.Sub.c.
End Iy.

Module Iyc.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Y. Definition c := 0. End Y.
Module Type UD. Module Sub : MT := Id Y. End UD.
Declare Module D : UD.
Definition s := D.Sub.c.
End Iyc.

Module R3d.
Module Type T. End T.
Module Type FUN (X : T). Parameter c : nat. End FUN.
Axiom a : nat.
Module A0 (X : T). Definition c := a. End A0.
Module Type KT. Module G : FUN := A0. End KT.
Module Y. Module G := A0. End Y.
Module Type UD. Module K : KT := Y. End UD.
Declare Module D : UD.
Module B. End B.
Module S := D.K.G B.
Definition s := S.c.
End R3d.

Module B1m.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Hq (X : ELT). Definition c := ax. End Hq.
Module Q0 := Hq B.
Module Q := Q0.
Module Type UD. Module Sub : MT := Id Q. End UD.
Declare Module D : UD.
Definition s := D.Sub.c.
End B1m.

Module B2m.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Y. Definition c := ax. End Y.
Module Type UD. Module Sub : MT := Y. End UD.
Module Type UD0. Declare Module Sub : MT. End UD0.
Module Type FT. Declare Module D : UD0. End FT.
Module F (X : ELT) : FT. Declare Module D : UD. End F.
Module R := F A.
Definition s := R.D.Sub.c.
End B2m.

Module R3m.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type NT. Parameter c : nat. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Hq (X : ELT). Module N. Definition c := ax. End N. End Hq.
Module Q := Hq B.
Module Type UD. Module Sub : MT := Q. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module O : OT. Declare Module D : UD. End O.
Definition s := O.D.Sub.N.c.
End R3m.

Module R2m.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type NT. Parameter c : nat. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Y. Module N. Definition c := ax. End N. End Y.
Module Type UD2. Module K : MT := Y. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Sub := D2.K. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.c.
End R2m.

Module RNm.
Module Type ELT. End ELT.
Module A. End A.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Id (X : MT) := X.
Module Hq (Z : ELT). Module G (W : ELT). Definition c := ax. End G. End Hq.
Module Q := Hq B.
Module Type UD. Module Sub := Id Q. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Module S := R.Sub.G B.
Definition s := S.c.
End RNm.

Module R1m.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type NT. Parameter c : nat. End NT.
Module Type MT. Declare Module N : NT. End MT.
Module Id (X : MT) := X.
Module Y. Module N. Definition c := ax. End N. End Y.
Module Type UD. Module Sub : MT := Id Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.N.c.
End R1m.

Module Rk.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type MT. Parameter c : nat. End MT.
Module Y. Definition c := ax. End Y.
Module Type UD. Module Sub : MT := Y. End UD.
Declare Module D : UD.
Module F (X : ELT). Definition k := D.Sub.c. End F.
Module R := F A.
Definition s := R.k.
End Rk.

Module RNd2.
Module Type ELT. End ELT.
Module A. End A.
Axiom ax : nat.
Module Type MT. Definition c : nat := ax. End MT.
Module Y. Definition c := ax. End Y.
Module Type UD. Module Sub : MT := Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module R := DF A.
Definition s := R.Sub.c.
End RNd2.

Module IdP.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module Id (X : MT) := X.
Module Id' (X : MT) := Id X.
Module Y. Module N. Definition c := ax. End N. End Y.
Module Type UD. Module Sub : MT := Id' Y. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module O : OT. Declare Module D : UD. End O.
Definition s := O.D.Sub.N.c.
End IdP.

Module IdN.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module N : CT. End MT.
Module IdN (X : CT) := X.
Module Y. Module N0. Definition c := ax. End N0. Module N := IdN N0. End Y.
Module Type UD. Module Sub : MT := Y. End UD.
Declare Module D : UD.
Definition s := D.Sub.N.c.
End IdN.

Module IdAl.
Axiom ax : nat.
Axiom ax2 : nat.
Module Type CT. Parameter c : nat. End CT.
Module Id (X : CT) := X.
Module Y. Definition c := ax. End Y.
Module E := Id Y.
Module C : CT := E.
Module Type MT. Parameter c : nat. End MT.
Module Y2. Definition c := ax2. End Y2.
Module Type UD. Module Sub : MT := Y2. End UD.
Declare Module D : UD.
Definition s := C.c + D.Sub.c.
End IdAl.

Module Ro.
Module Type ELT. End ELT.
Module B. End B.
Axiom ax : nat.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module G (W : ELT) : CT. End MT.
Module Id (X : MT) := X.
Module Y. Module G (W : ELT). Definition c := ax. End G. End Y.
Module Type UD. Module Sub := Id Y. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module O : OT. Declare Module D : UD. End O.
Module S := O.D.Sub.G B.
Definition s := S.c.
End Ro.

Module LI.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Axiom ax : nat.
Axiom ax2 : nat.
Module Y. Definition c := ax. End Y.
Module Y2. Definition c := ax2. End Y2.
Module Type UD. Module Sub := Id Y. Module K : MT := Y2. End UD.
Declare Module D : UD.
Definition s := D.Sub.c + D.K.c.
End LI.

Module IdTwice.
Module Type T. End T.
Module B. End B.
Axiom ax2 : nat.
Module Type PT. Parameter p : nat. End PT.
Module G (X : T) : PT. Definition p := ax2. End G.
Module Z := G B.
Module Type MT. Parameter c : nat. End MT.
Module Id (X : MT) := X.
Module Y. Definition c := Z.p. End Y.
Module Q := Id Y.
Module Type UD. Module Sub : MT := Id Q. End UD.
Declare Module D : UD.
Definition s := D.Sub.c.
End IdTwice.

Print Assumptions Iu.s.
Print Assumptions It.s.
Print Assumptions Ia.s.
Print Assumptions Iy.s.
Print Assumptions Iyc.s.
Print Assumptions R3d.s.
Print Assumptions B1m.s.
Print Assumptions B2m.s.
Print Assumptions R3m.s.
Print Assumptions R2m.s.
Print Assumptions RNm.s.
Print Assumptions R1m.s.
Print Assumptions Rk.s.
Print Assumptions RNd2.s.
Print Assumptions IdP.s.
Print Assumptions IdN.s.
Print Assumptions IdAl.s.
Print Assumptions Ro.s.
Print Assumptions LI.s.
Print Assumptions IdTwice.s.
