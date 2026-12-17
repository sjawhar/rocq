(* Rows S27 to S34 of misc/statement_report_functor.sh, library T.Held,
   compiled with -noinit, before this test's forge.ml rewrites it (shape
   held): the resolvers of I and K map them to Q, and M's maps M to P.
   Those three structures hold one functor and no constant, so the forged
   entries rename no constant.

   P's Id2 verdict walks U.V: resolving U first computes Q under P's mark;
   V then leads to W, whose copy verdict reads the held Q answer. That hit
   must mark W's computation too: otherwise W is cached as a copy and sw
   names W.q only after sp. W's body defines q as tt, and every statement
   is closed, alone, repeated, or after the other statements. *)
Inductive unit : Set := tt.
Module Type FT. Parameter p : unit. End FT.
Module Type ST. Parameter q : unit. End ST.
Module Type WT. Parameter q : unit. Declare Module Id2 (A : FT) : FT. End WT.
Module Z : FT. Definition p := tt. End Z.
Module Tm. Definition p := tt. End Tm.
Module M. Module FF (A : FT) : ST. Definition q := tt. End FF. End M.
Module K.
 Module G (A : FT) : WT.
  Definition q := tt.
  Module Id2 (B : FT) := B.
 End G.
End K.
Module W := K.G Z.
Module Type VT. Module V := W. End VT.
Module TmV. Module V := W. End TmV.
Module I. Module IdU (A : VT) := A. End I.
Module U : VT := I.IdU TmV.
Module P := U.V.Id2 Tm.
Module Q := M.FF Z.
Definition sp := P.p.
Definition sw := W.q.
Definition sq := Q.q.
