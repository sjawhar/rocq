(* Rows F801 to F810 of misc/statement_report_functor.sh: one module for
   each shape whose statement reaches through a functor application an
   object that Print Assumptions names, or (RB, RB0) a field whose body the
   kernel does not check, and that a closure reading the environment, not
   the implementation, can miss. The flag of each
   statement is set: its base reading tries a functor application.

   F801, F802 (RA): R := F A0, whose result type RT gives Sub a structure
   in its text while F's body defines Sub.In.c from ax; s reads it through
   the typed alias C : InT := R.Sub.In and s2 through the sealed identity
   application IdIn R.Sub.In. The report names ax, as Print Assumptions
   does. F803 (RA): s0 reads R.Sub.In.c directly, and names ax.

   F804 (RC): R := O.Sub.G N is a copy of O's type, whose hidden
   implementation writes K := Q; W := H N reaches Q.qc. The report names
   both R.K.qc and Q.qc, as Print Assumptions does.

   F805 (RF): D.M's type MT writes K : KT := Z, a manifest in the
   unchecked manifest's own type, while M := Y reaches G B0's ax. The
   report names D.M.K.c beside ax. F806 (RF): the same with MT1 declaring
   K with no manifest: D1.M.K.c beside ax.

   F807 (RH): Sub : KT := Id D2.K in the type of D, whose argument K :
   KT := Y lives only in D2's declared type, Y := G B0 reaching ax. The
   report names D.Sub.c and D2.K.c beside ax. F808 (RH): the typed alias
   Sub : KT := D2.K: Da.Sub.c and D2.K.c beside ax.

   F809 (RB): DT gives E a sealed structure defining c as 0, whose body
   the kernel does not check against an implementation (coqc accepts M,
   whose E defines c from ax2). s reads D.E.c through F A0's body; the
   report names D.E.c, where Print Assumptions is closed. F810 (RB0): the
   same library without M. *)

Set Printing Fully Qualified.

Module RA.
Module Type T. End T.
Module A0. End A0.
Axiom ax : nat.
Module Type InT. Parameter c : nat. End InT.
Module Type US. Module In. Parameter c : nat. End In. End US.
Module Type RT.
  Module Sub : US.
    Module In. Definition c : nat := 0. End In.
  End Sub.
End RT.
Module F (X : T) : RT.
  Module Sub : US.
    Module In. Definition c : nat := ax. End In.
  End Sub.
End F.
Module R := F A0.
Module C : InT := R.Sub.In.
Module IdIn (X : InT) : InT := X.
Module C2 := IdIn R.Sub.In.
Definition s  := C.c.
Definition s2 := C2.c.
Definition s0 := R.Sub.In.c.
End RA.

Module RC.
Module Type ELT. Parameter t : nat. End ELT.
Module Type QT. Parameter qc : nat. End QT.
Module Q. Axiom qc : nat. End Q.
Module Type ST. Declare Module K : QT. Parameter d : nat. End ST.
Module N. Definition t := 0. End N.
Module X0 (X : ELT) : ST. Module K := Q. Definition d : nat := 0. End X0.
Module Type USUB. Declare Module G (X : ELT) : ST. End USUB.
Module Type U. Declare Module Sub : USUB. End U.
Module O : U. Module Sub. Module G := X0. End Sub. End O.
Module R := O.Sub.G N.
Module Type ET. Parameter e : nat. End ET.
Module H (X : ELT) : ET. Definition e : nat := Q.qc. End H.
Module W := H N.
Definition f := R.K.qc + W.e.
End RC.

Module RF.
Module Type T. End T.
Module B0. End B0.
Axiom ax : nat.
Module Type KT. Parameter c : nat. End KT.
Module Z. Definition c : nat := 0. End Z.
Module G (X : T). Definition c : nat := ax. End G.
Module Y. Module K := G B0. End Y.
Module Type MT. Module K : KT := Z. End MT.
Module Type DT. Module M : MT := Y. End DT.
Declare Module D : DT.
Definition s := D.M.K.c.

Module Type MT1. Declare Module K : KT. End MT1.
Module Type DT1. Module M : MT1 := Y. End DT1.
Declare Module D1 : DT1.
Definition s1 := D1.M.K.c.
End RF.

Module RH.
Module Type T. End T.
Module B0. End B0.
Axiom ax : nat.
Module Type KT. Parameter c : nat. End KT.
Module G (X : T). Definition c : nat := ax. End G.
Module Y := G B0.
Module Type DT2. Module K : KT := Y. End DT2.
Declare Module D2 : DT2.
Module Id (X : KT) := X.
Module Type DT. Module Sub : KT := Id D2.K. End DT.
Declare Module D : DT.
Definition s := D.Sub.c.

Module Type DTa. Module Sub : KT := D2.K. End DTa.
Declare Module Da : DTa.
Definition sa := Da.Sub.c.
End RH.

Module RB.
Module Type T. End T.
Module A0. End A0.
Axiom ax2 : nat.
Module Type ET. Parameter c : nat. End ET.
Module Type DT.
  Module E : ET. Definition c : nat := 0. End E.
End DT.
Module M : DT.
  Module E : ET. Definition c : nat := ax2. End E.
End M.
Declare Module D : DT.
Module F (X : T). Definition k : nat := D.E.c. End F.
Module R := F A0.
Definition s := R.k.
End RB.

Module RB0.
Module Type T. End T.
Module A0. End A0.
Axiom ax2 : nat.
Module Type ET. Parameter c : nat. End ET.
Module Type DT.
  Module E : ET. Definition c : nat := 0. End E.
End DT.
Declare Module D : DT.
Module F (X : T). Definition k : nat := D.E.c. End F.
Module R := F A0.
Definition s := R.k.
End RB0.

Print Assumptions RA.s.
Print Assumptions RA.s2.
Print Assumptions RA.s0.
Print Assumptions RC.f.
Print Assumptions RF.s.
Print Assumptions RF.s1.
Print Assumptions RH.s.
Print Assumptions RH.sa.
Print Assumptions RB.s.
Print Assumptions RB0.s.
