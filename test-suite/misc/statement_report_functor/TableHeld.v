(* Row Y11 of misc/statement_report_functor.sh, compiled with -noinit as
   T.TableHeld, then forged by this directory's forge.ml (shape
   three_held): Three.v (rows S20 to S26) with L's H the functor alias
   H := N.FF, and with the delta resolver of L mapping L to P, not Q. As in
   shape three, the resolvers of M, N and K map M to Q, N to A and K to P.
   M, N, K and L are structures that hold one functor (L's is an alias of
   N.FF) and no constant, so the forged entries rename no constant.

   The copy verdict of each application reads the module that holds its
   functor, whose forged link leads to another application: the resolution
   of P := M.Id2 Tm asks that of Q := N.FF Z, which asks that of A := K.G Z,
   which asks that of P, round Three.v's cycle of three. O := L.H Z is
   outside the cycle. Its resolution first reads L, whose link leads to P,
   so it resolves P, and Q and A below P, inside its own resolution; then,
   along the alias L.H := N.FF, it reads N, whose link leads to A, and asks
   A again once P's resolution has ended. read_at reads Q.q and read_ba
   reads O.q, each through a definition; ST leaves q without a body and
   each functor's body defines it as tt. both reads read_at and read_ba.
   The labels read_at and read_ba hash equally, as in TableContext.v (row
   Y7), so both's closure visits read_at first. *)
Inductive unit : Set := tt.
Module Type FT. Parameter p : unit. End FT.
Module Type ST. Parameter q : unit. End ST.
Module Z : FT. Definition p := tt. End Z.
Module Tm. Definition p := tt. End Tm.
Module M. Module Id2 (X : FT) : FT := X. End M.
Module N. Module FF (Y : FT) : ST. Definition q := tt. End FF. End N.
Module K. Module G (Y : FT) : ST. Definition q := tt. End G. End K.
Module L. Module H := N.FF. End L.
Module P := M.Id2 Tm.
Module Q := N.FF Z.
Module A := K.G Z.
Module O := L.H Z.
Definition read_at : unit := Q.q.
Definition read_ba : unit := O.q.
Definition both : unit := (fun (_ _ : unit) => tt) read_at read_ba.
