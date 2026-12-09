(* Rows F647 to F654 of misc/statement_report_functor.sh: an implementation
   application Q := Id P0 reached through an alias that a declared module's
   type holds: (a) E := Q in D2's type, read through M2 : MT0 := D2.E.Sub0
   (and unsealed M2u := D2.E.Sub0); (b) Sub := Q.Sub0 in D's type, read
   through M : MT0 := D.Sub (and unsealed Mu := D.Sub). Reading the
   implementation application Q := Id P0 through the declared alias or its
   read-on charges its steps on the walk: with -d statement-report-walk, the
   walk line of M2 answers the module T.DeclImplApp.D2.E.Sub0 in 4 steps,
   and that of M answers T.DeclImplApp.D.Sub in 4 steps. Each statement
   ending in _closed names nothing, and each ending in _ax names
   T.DeclImplApp.ax, as Print Assumptions does. *)
Set Printing Fully Qualified.
Module Type MT0.
  Parameter x_closed : nat.
  Parameter x_ax : nat.
End MT0.
Module Type OT0S.
  Declare Module Sub0 : MT0.
End OT0S.
Axiom ax : nat.
Module P0.
  Module Sub0.
    Definition x_closed : nat := 0.
    Definition x_ax : nat := ax.
  End Sub0.
End P0.
Module Id (Y : OT0S) := Y.
Module Q := Id P0.
(* (a) declared alias E := Q, read through M2 / M2u := D2.E.Sub0 *)
Module Type DT2.
  Module E := Q.
End DT2.
Declare Module D2 : DT2.
Module M2 : MT0 := D2.E.Sub0.
Module M2u := D2.E.Sub0.
Definition s2_closed : nat := M2.x_closed.
Definition s2_ax : nat := M2.x_ax.
Definition s2u_closed : nat := M2u.x_closed.
Definition s2u_ax : nat := M2u.x_ax.
(* (b) declared alias Sub := Q.Sub0, read through M / Mu := D.Sub *)
Module Type DT.
  Module Sub := Q.Sub0.
End DT.
Declare Module D : DT.
Module M : MT0 := D.Sub.
Module Mu := D.Sub.
Definition s_closed : nat := M.x_closed.
Definition s_ax : nat := M.x_ax.
Definition su_closed : nat := Mu.x_closed.
Definition su_ax : nat := Mu.x_ax.
Print Assumptions s2_closed.
Print Assumptions s2_ax.
Print Assumptions s2u_closed.
Print Assumptions s2u_ax.
Print Assumptions s_closed.
Print Assumptions s_ax.
Print Assumptions su_closed.
Print Assumptions su_ax.
