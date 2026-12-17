(* Row C47 of misc/statement_report_functor.sh: thm47 names the pre-checked
   Pre.Shared.bz, which the honest answer reaches through Pre.Shared.Oz.y's
   implementation (Oz.y := Pz.L.M.x, Pz := FUz Z, M.x := bz) under the
   read-implementation guard. Pre.Shared holds bz and that layout; the
   challenge requires the library and states thm47 Admitted. The config
   permits Pre.Shared.bz for thm47, so the honest answer passes; fail-config,
   which permits nothing, makes thm47 fail, naming bz. *)

Require Import Pre.Shared.

Theorem thm47 : exists n : nat, n = n.
Proof.
Admitted.
