(* Rows S20 to S26 of misc/statement_report_functor.sh, library T.Three,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   three): forge.ml makes the delta resolver of M map M to Q, that of N map
   N to A, that of K map K to P, and that of L map L to Q. M, N, K and L are
   structures that hold one functor and no constant, as X in Forged.v, so
   the forged entries rename no constant.

   The copy verdict of each application reads the module that holds its
   functor, whose forged link leads to another application, which the walk
   resolves: the resolution of P := M.Id2 Tm asks that of Q := N.FF Z,
   which asks that of A := K.G Z, which asks that of P, round a cycle of
   three; the resolution of O := L.H Z, outside the cycle, asks that of Q.
   sp reaches P.p, and sq, sa and so reach Q.q, A.q and O.q, which ST leaves
   without a body and each functor's body defines as tt. Each row reads
   some of them, alone or after another, and each statement's lines are the
   same in every request file. *)
Inductive unit : Set := tt.
Module Type FT. Parameter p : unit. End FT.
Module Type ST. Parameter q : unit. End ST.
Module Z : FT. Definition p := tt. End Z.
Module Tm. Definition p := tt. End Tm.
Module M. Module Id2 (X : FT) : FT := X. End M.
Module N. Module FF (Y : FT) : ST. Definition q := tt. End FF. End N.
Module K. Module G (Y : FT) : ST. Definition q := tt. End G. End K.
Module L. Module H (Y : FT) : ST. Definition q := tt. End H. End L.
Module P := M.Id2 Tm.
Module Q := N.FF Z.
Module A := K.G Z.
Module O := L.H Z.
Definition sp := P.p.
Definition sq := Q.q.
Definition sa := A.q.
Definition so := O.q.
