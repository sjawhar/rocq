(* Rows F690 to F706: a manifest in a declared module's own type that the
   kernel does not check binds no implementation of that type
   (kernel/subtyping.ml compares module types alone), so the report names the
   parameter the type declares and adds what the manifest's expression
   reaches, where Print Assumptions follows the expression alone (pinned).
   Typed module manifests K : KT := Y in the result type of a functor
   declared with no body: through an application of it (f, F690), an
   identity application of that application (fi, F691), a submodule of the
   type (fm, F692), a target whose c is an axiom (fa, F693), a structure
   (fd, F694), a closed structure (fy, F695), a closed application (fz,
   F696), and an opaque field whose proof uses ax (fo, F706). Through D,
   declared with no body, and E := D: where the base's reading tries the
   target's application Y := FY N and gives up (g, ge: F697, F698; walk
   line "base Top.DeclMan.D.K: reads a functor application: its reading of
   the fields of Top.DeclMan.D.K applied the functor Top.DeclMan.FY"), a
   try counts (architect, 0283f7da, 82e695c8) and the report names D.K.c
   beside ax under rule 4, as F716 does; where it tries none,
   Kd : KT := Yd, the report keeps the base's (gd, F699). Functor
   aliases, typed and untyped, in a declared module's type: each
   application is a copy of FUN that names c
   beside what A's body reaches (ff, fu, fz2: F700 to F702). A typed manifest
   at an ancestor of the field's module (f15, F703; through an identity
   application, f15i, F704); an untyped alias there, which the kernel
   checks, is followed (f15u, F705). *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type KT. Parameter c : nat. End KT.
Module Type KTl. Parameter l : nat. End KTl.
Module Type CT. Parameter c : nat. End CT.
Module Type MT. Declare Module K : KT. End MT.
Module Type FUN (X : ELT). Parameter c : nat. End FUN.
Axiom ax : nat.
Axiom a : nat.
Module N. Definition t := 0. End N.
Module FY (Z : ELT). Definition c := ax. End FY.
Module FYz (Z : ELT). Definition c := 0. End FYz.
Module Y := FY N.
Module Yz := FYz N.
Module Ya. Axiom c : nat. End Ya.
Module Yd. Definition c := ax. End Yd.
Module Ys. Definition c := 0. End Ys.
Module Yo. Lemma l : nat. Proof. exact ax. Qed. End Yo.
Module FYM (Z : ELT). Module K. Definition c := ax. End K. End FYM.
Module YM := FYM N.

Module Type UD. Module K : KT := Y. End UD.
Declare Module DF (Z : ELT) : UD.
Module P := DF N.
Definition f := P.K.c.
Module IdU (X : UD) := X.
Module Pi := IdU P.
Definition fi := Pi.K.c.
Module Type UDm. Module M. Module K : KT := Y. End M. End UDm.
Declare Module DFm (Z : ELT) : UDm.
Module Pm := DFm N.
Definition fm := Pm.M.K.c.
Module Type UDa. Module K : KT := Ya. End UDa.
Declare Module DFa (Z : ELT) : UDa.
Module Pa := DFa N.
Definition fa := Pa.K.c.
Module Type UDd. Module K : KT := Yd. End UDd.
Declare Module DFd (Z : ELT) : UDd.
Module Pd := DFd N.
Definition fd := Pd.K.c.
Module Type UDy. Module K : KT := Ys. End UDy.
Declare Module DFy (Z : ELT) : UDy.
Module Py := DFy N.
Definition fy := Py.K.c.
Module Type UDz. Module K : KT := Yz. End UDz.
Declare Module DFz (Z : ELT) : UDz.
Module Pz := DFz N.
Definition fz := Pz.K.c.
Module Type UDo. Module K : KTl := Yo. End UDo.
Declare Module DFo (Z : ELT) : UDo.
Module Po := DFo N.
Definition fo := Po.K.l.

Module Type UDn. Module K : KT := Y. Module Kd : KT := Yd. End UDn.
Declare Module D : UDn.
Module E := D.
Definition g := D.K.c.
Definition ge := E.K.c.
Definition gd := D.Kd.c.

Module A (X : ELT) : CT. Definition c := a. End A.
Module Az (X : ELT) : CT. Definition c := 0. End Az.
Module Type DTF. Module Gf : FUN := A. Module Gu := A. Module Gz : FUN := Az. End DTF.
Declare Module Df : DTF.
Module Rf := Df.Gf N.
Module Ru := Df.Gu N.
Module Rz := Df.Gz N.
Definition ff := Rf.c.
Definition fu := Ru.c.
Definition fz2 := Rz.c.

Module Type UDM. Module M : MT := YM. End UDM.
Declare Module DFM (Z : ELT) : UDM.
Module PM := DFM N.
Definition f15 := PM.M.K.c.
Module IdM (X : UDM) := X.
Module PMi := IdM PM.
Definition f15i := PMi.M.K.c.
Module Type UDMu. Module M := YM. End UDMu.
Declare Module DFMu (Z : ELT) : UDMu.
Module PMu := DFMu N.
Definition f15u := PMu.M.K.c.

Print Assumptions f.
Print Assumptions fi.
Print Assumptions fm.
Print Assumptions fa.
Print Assumptions fd.
Print Assumptions fy.
Print Assumptions fz.
Print Assumptions fo.
Print Assumptions g.
Print Assumptions ge.
Print Assumptions gd.
Print Assumptions ff.
Print Assumptions fu.
Print Assumptions fz2.
Print Assumptions f15.
Print Assumptions f15i.
Print Assumptions f15u.
