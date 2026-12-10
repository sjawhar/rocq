(* Row Y7, compiled with -noinit and forged with decl6wk, as K7 is:
   D.X := W0 becomes D.X := W.K, keeping the type and resolver.
   read_at reads through W; read_ba reads D.X directly. The labels hash
   equally (String.hash uses base 19, and 19 * 'a' + 't' = 19 * 'b' + 'a'),
   so HMap.SetMake.elements (clib/hMap.ml) compares their labels and
   reverses them. closure's List.rev_append (check_closure.ml) then visits
   read_at first. Row Y7 (table_context_row) requires only these walks of
   the computation contexts: the walk lines for W on read_at and both, and
   for D.X on read_ba and both. *)
Inductive unit : Set := tt.
Module W0. Module K. Axiom c : unit. End K. End W0.
Module Type T. Module X := W0. End T.
Declare Module D : T.
Module W := D.X.
Definition st := W.K.c.
Module Type KT. Parameter c : unit. End KT.
Module Type WT. Declare Module K : KT. End WT.
Module Type FT. Parameter p : unit. End FT.
Module F (A : WT) : FT. Definition p := A.K.c. End F.
Module R := F W.
Definition s := R.p.
Module Id (A : WT) := A.
Module R2 : WT := Id W.
Definition s2 := R2.K.c.
Definition read_at : unit := st.
Definition read_ba : unit := D.X.K.c.
Definition both : unit := (fun (_ _ : unit) => tt) read_at read_ba.
