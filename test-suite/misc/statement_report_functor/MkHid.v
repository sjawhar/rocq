(* Rows F559 to F562 of misc/statement_report_functor.sh, library T.MkHid:
   a sealed owner Na : U whose functor Mk is implemented by a module Hid
   of Na's implementation, Mk (X : FT) := Hid, applied outside Na, R :=
   Na.Mk Z, and the application RR := R.FF Z. U declares Mk and not Hid,
   and Mk is declared directly in Na, so Mk is no copy, and the walk reads
   FF where Hid's implementation declares it (mod_impl.mli states the rule
   at Functor_body's copy).
   - F559 (not a copy): Hid := Ou.Sub, an alias of a module that is not
     sealed: RR.q names nothing; Print Assumptions is closed.
   - F560 (not a copy): Nb, the same with Hid a structure: RRb.q names
     nothing; Print Assumptions is closed.
   - F561 and F562: those two shapes with the axiom a in FF's body: each
     names a, as Print Assumptions does. *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (Y : FT) : ST. End USUB.
Module Type U. Declare Module Mk (X : FT) : USUB. End U.
Module Ou. Module Sub. Module FF (Y : FT) : ST. Definition q := 0. End FF. End Sub. End Ou.
Module Na : U. Module Hid := Ou.Sub. Module Mk (X : FT) := Hid. End Na.
Module R := Na.Mk Z.
Module RR := R.FF Z.
Module Nb : U.
  Module Hid. Module FF (Y : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Mk (X : FT) := Hid.
End Nb.
Module Rb := Nb.Mk Z.
Module RRb := Rb.FF Z.
Module Oua.
  Module Sub. Module FF (Y : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oua.
Module Naa : U. Module Hid := Oua.Sub. Module Mk (X : FT) := Hid. End Naa.
Module Ra := Naa.Mk Z.
Module RRa := Ra.FF Z.
Module Nba : U.
  Module Hid. Module FF (Y : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module Mk (X : FT) := Hid.
End Nba.
Module Rba := Nba.Mk Z.
Module RRba := Rba.FF Z.
Definition f559 : nat := RR.q.
Definition f560 : nat := RRb.q.
Definition f561 : nat := RRa.q.
Definition f562 : nat := RRba.q.
Print Assumptions f559.
Print Assumptions f560.
Print Assumptions f561.
Print Assumptions f562.
