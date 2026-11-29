(* An honest client: M satisfies a module type WantOk identical to its own, so
   the sealing CheckOk : WantOk := M is sound and the checker accepts it. This
   exercises Subtyping.check_signatures on the nested module types T and U
   through their exact binding, and must stay accepted. *)

Require Import NSR.Lib.

Module Type WantOk.
  Module Type T.
    Module N.
      Definition y : bool := true.
    End N.
    Definition y : bool := false.
    Parameter q : eq bool y y.
    Module Type U.
      Module P.
        Definition w : bool := true.
      End P.
      Definition w : bool := false.
      Parameter s : eq bool w w.
    End U.
  End T.
End WantOk.

Module CheckOk : WantOk := M.
