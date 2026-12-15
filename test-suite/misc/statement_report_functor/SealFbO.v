(* Rows V29 to V32 of misc/statement_report_functor.sh, in the library
   T.SealFbO, compiled with the init library, whose tactics its opaque
   proofs need, which forge.ml of this directory (shape declared-no-g) turns
   into a library coqc refuses to write: the stored type of the declared
   functor DF declares no G. SealFb.v's shape, where X0 and each functor the
   walk could reach through USG's text (Fh, XK.F, Mk N's F) are unsealed and
   give their field an opaque body, and each statement's module is sealed by
   a type that hides that field: so a reading that took that text for an
   implementation would close the statement, while it names the sealed
   parameter (f: R.q, fh: Rh.c, fk: Rk.c, fp: Rp.c). *)
Module Type ELT. Parameter t : nat. End ELT.
Module Type CT. Parameter c : nat. End CT.
Module N. Definition t := 0. End N.
Module Fh (X : ELT). Lemma c : nat. Proof. exact 0. Qed. End Fh.
Module XK. Module F (X : ELT). Lemma c : nat. Proof. exact 0. Qed. End F. End XK.
Module Mk (X : ELT). Module F (Y : ELT). Lemma c : nat. Proof. exact 0. Qed. End F. End Mk.
Module X0 (X : ELT).
  Lemma q : nat. Proof. exact 0. Qed.
  Module H := Fh.
  Module K := XK.
  Module P := Mk N.
End X0.
Module Type ST.
  Parameter q : nat.
  Module H := Fh.
  Module K := XK.
  Module P := Mk N.
End ST.
Module Type USG. Module G := X0. End USG.
Module Type USD. Declare Module G (X : ELT) : ST. End USD.
Declare Module DF (Y : ELT) : USD.
Module O : USG := DF N.
Module R : ST := O.G N.
Module Rh : CT := R.H N.
Module Rk : CT := R.K.F N.
Module Rp : CT := R.P.F N.
Definition f := R.q.
Definition fh := Rh.c.
Definition fk := Rk.c.
Definition fp := Rp.c.
