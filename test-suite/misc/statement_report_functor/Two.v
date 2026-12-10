(* Rows S15 to S19 of misc/statement_report_functor.sh, library T.Two,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   two): forge.ml makes the delta resolver of M map M to Q, and that of N
   map N to P. M and N are structures that hold one functor and no
   constant, as X in Forged.v, so the forged entries rename no constant.

   P := M.Id2 Tm applies an ascribed functor, so the kernel gives P no link
   to Tm, and the walk answers P with the module Tm whatever Id2's copy
   verdict is. That verdict reads M, whose forged link leads to Q, an
   application the walk resolves. Q := N.FF Z: its copy verdict reads N,
   whose forged link leads to P. So the resolution of P asks Q, and the
   resolution of Q asks P, which the resolution of the one asked first
   meets again. sp reaches P.p, sq reaches Q.q, which ST leaves without a
   body and FF's body defines as tt. Each row reads sq or sp, alone, after
   the other or twice, and each statement's lines are the same in every
   request file. *)
Inductive unit : Set := tt.
Module Type FT. Parameter p : unit. End FT.
Module Type ST. Parameter q : unit. End ST.
Module Z : FT. Definition p := tt. End Z.
Module Tm. Definition p := tt. End Tm.
Module M. Module Id2 (X : FT) : FT := X. End M.
Module N. Module FF (Y : FT) : ST. Definition q := tt. End FF. End N.
Module P := M.Id2 Tm.
Module Q := N.FF Z.
Definition sp := P.p.
Definition sq := Q.q.
