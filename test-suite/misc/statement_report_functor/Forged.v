(* Row S14 of misc/statement_report_functor.sh, library T.Forged before
   this test's forge.ml rewrites it (shape module-alias-delta): forge.ml
   makes the delta resolver of X map X to R, so that
   Mod_subst.mp_is_alias (mod_delta X) X holds and mp_of_delta gives R,
   while X stays a structure and R stays the application X.FF Z. X declares
   no constant, so the forged resolver renames no constant. s reaches R.q,
   which ST leaves without a body; c reaches no module. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module X. Module FF (Y : FT) : ST. Definition q := 0. End FF. End X.
Module R := X.FF Z.
Definition s := R.q.
Definition c := 0.
