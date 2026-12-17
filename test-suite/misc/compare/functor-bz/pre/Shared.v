(* The library the config declares pre-checked, for row C47 of
   misc/statement_report_functor.sh: the axiom bz and the sealed functor
   application Pz := FUz Z, whose field M.x is defined from bz, read through
   the sealed Oz.y := Pz.L.M.x. The sealing type OSz gives Oz.y no body, so
   the closure that does not enter functor applications names nothing of
   Oz.y; the read-implementation guard reaches its implementation and names
   bz. The config permits Pre.Shared.bz, a pre-checked constant the two
   sides hold at the same bytes, so the honest answer passes; with nothing
   permitted it fails, naming bz. *)

Module Type FT. Parameter p : nat. End FT.
Module Z : FT. Definition p := 0. End Z.
Axiom bz : nat.
Module Type SMz. Definition x : nat := 0. End SMz.
Module Type TLz. Declare Module M : SMz. End TLz.
Module FUz (X : FT). Module L : TLz. Module M. Definition x := (fun _ : nat => 0) bz. End M. End L. End FUz.
Module Pz := FUz Z.
Module Type OSz. Parameter y : nat. End OSz.
Module Oz : OSz. Definition y := Pz.L.M.x. End Oz.
