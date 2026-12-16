(* Row V43 of misc/statement_report_functor.sh: the sealed P : PT holds,
   in its implementation alone, the identity application Q := Id X, and
   its D and D2 are aliases of Q.D and Q.D2. The environment holds no
   module on P's paths as an application, so only the base's reading of
   P.Q's fields applies a functor. h and g read the typed manifest
   K : KT := Y of P.D and P.D2, which the kernel does not check; k reads
   it at X.D2, with no application. Alone, h's and g's base readings
   compute P.Q's fields inside their own, apply Id and set the statement's
   r-same flag, so the report names the parameter beside ax; k's flag is
   clear, and its report is the base's. After h, g's reading finds P.Q's
   fields kept: the attempt kept with them must reach g's flag, or g gets
   the base's report. *)
Set Printing Fully Qualified.
Module Type KT. Parameter c : nat. End KT.
Axiom ax : nat.
Module Y. Definition c : nat := ax. End Y.
Module Type UD. Module K : KT := Y. End UD.
Module Type PT. Declare Module D : UD. Declare Module D2 : UD. End PT.
Module X. Declare Module D : UD. Declare Module D2 : UD. End X.
Module Id (W : PT) := W.
Module P : PT.
  Module Q := Id X.
  Module D := Q.D.
  Module D2 := Q.D2.
End P.
Definition h : nat := P.D.K.c.
Definition g : nat := P.D2.K.c.
Definition k : nat := X.D2.K.c.
Print Assumptions h.
Print Assumptions g.
Print Assumptions k.
