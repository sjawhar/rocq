(* Row V60 of misc/statement_report_functor.sh, forged by this test's
   forge.ml (shape refused-parent): in the structure B, which declares
   D : DT, the sealed K : KT := Placeholder becomes K := B, so the reading
   refuses B.K.K, whose prefix B.K holds the same module. s reads
   B.K.K.D.E.c, a child of that refused parent: the environment holds it
   below the seal K : KT, KT's text E : CT, whose c has no body, while D's
   own type DT gives E c := tt. Past the refusal the reading takes the text,
   not the declared module's entry, so the report names B.K.K.D.E.c. *)
Inductive unit : Set := tt.
Module Type CT. Parameter c : unit. End CT.
Module Type DT. Module E. Definition c : unit := tt. End E. End DT.
Module Type DTt. Declare Module E : CT. End DTt.
Module Type KT. Module K. Declare Module D : DTt. End K. End KT.
Module Placeholder. Module K. Declare Module D : DTt. End K. End Placeholder.
Module B.
  Declare Module D : DT.
  Module K : KT := Placeholder.
End B.
Definition s : unit := B.K.K.D.E.c.
