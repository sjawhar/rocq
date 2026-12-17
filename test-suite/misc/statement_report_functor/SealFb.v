(* Rows V24 to V27 of misc/statement_report_functor.sh, in the library
   T.SealFb, compiled with -noinit, which forge.ml of this directory (shape
   declared-no-g) turns into a library coqc refuses to write: the stored type
   of the declared functor DF declares no G. O : USG := DF N then has no
   implementation and no declared type that gives O.G, so the walk reaches
   the environment's entry for O.G, USG's text, which aliases G to X0. That
   text ties O.G to X0 in nothing the kernel records, so it stands for no
   implementation, at O.G or below it: R := O.G N and the applications read
   through R's type ST name their sealed parameter (f: R.q, fh: Rh.c,
   fk: Rk.c), and none is closed by X0's, Fh's or XK.F's bodies. fp also
   names Rp.c, the application Rp := R.P.F N of Mk N's F. *)
Inductive unit : Set := tt.
Module Type ELT. Parameter t : unit. End ELT.
Module Type CT. Parameter c : unit. End CT.
Module N. Definition t := tt. End N.
Module Fh (X : ELT) : CT. Definition c := tt. End Fh.
Module XK. Module F (X : ELT) : CT. Definition c := tt. End F. End XK.
Module Mk (X : ELT). Module F (Y : ELT) : CT. Definition c := tt. End F. End Mk.
Module Type ST.
  Parameter q : unit.
  Module H := Fh.
  Module K := XK.
  Module P := Mk N.
End ST.
Module X0 (X : ELT) : ST.
  Definition q := tt.
  Module H := Fh.
  Module K := XK.
  Module P := Mk N.
End X0.
Module Type USG. Module G := X0. End USG.
Module Type USD. Declare Module G (X : ELT) : ST. End USD.
Declare Module DF (Y : ELT) : USD.
Module O : USG := DF N.
Module R : ST := O.G N.
Definition f := R.q.
Module Rh := R.H N.
Definition fh := Rh.c.
Module Rk := R.K.F N.
Definition fk := Rk.c.
Module Rp := R.P.F N.
Definition fp := Rp.c.
