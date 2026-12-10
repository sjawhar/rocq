(* Row V7 of misc/statement_report_functor.sh, library T.C7, compiled with
   -noinit, before this test's forge.ml rewrites it (shape c7): K : BT := P
   becomes K := B, an alias of the structure that holds it, and
   R := B.FF Z becomes R := B.K.K.FF Z; K keeps its type BT, which declares
   FF with no body. The walk reads R's functor through B.K.K, the path the
   copy decision asks about, which holds K's module twice: that resolution
   is refused, so FF reads as BT's declared functor, a copy, and s names the
   field R.q that ST leaves without a body. R2 := B.FF Z is not forged, and
   t is closed. *)
Inductive unit : Set := tt.

Module Type FT. Parameter p : unit. End FT.
Module Type ST. Parameter q : unit. End ST.
Module Z : FT. Definition p := tt. End Z.

Module Type BT.
  Declare Module FF (Y : FT) : ST.
End BT.

Module P.
  Module FF (Y : FT) : ST. Definition q := tt. End FF.
End P.

Module B.
  Module FF (Y : FT) : ST. Definition q := tt. End FF.
  Module K : BT := P.
End B.

Module R := B.FF Z.
Module R2 := B.FF Z.

Definition s : unit := R.q.
Definition t : unit := R2.q.
