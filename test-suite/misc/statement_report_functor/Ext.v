(* Rows F24 (g8i), F25 (gid), F26 (gidi) and F27 (gboth) of
   misc/statement_report_functor.sh, in the library T.Ext: the source of
   dispatch://BET-1404/artifact/bet1404-pa-ext-txt. g8, g18i and g8a are no
   row's statements. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module FTh (X : FT) : ST. Axiom a : nat. Definition q := a. End FTh.
(* X8 public *)
Module M21 := FTh Z.
Module M22 := M21.
Definition g8 := M22.q.
Print Assumptions g8.
(* X8 implementation view *)
Module S8 : ST. Definition q := M22.q. End S8.
Definition g8i := S8.q.
Print Assumptions g8i.
(* identity functor applied to an application *)
Module Id (X : ST) := X.
Module E := Id M21.
Definition gid := E.q.
Print Assumptions gid.
Module Sid : ST. Definition q := E.q. End Sid.
Definition gidi := Sid.q.
Print Assumptions gidi.
(* both M21 and M22 from an implementation body *)
Module S2 : ST. Definition q := M21.q + M22.q. End S2.
Definition gboth := S2.q.
Print Assumptions gboth.
(* declared functor, implementation view *)
Declare Module DF (X : FT) : ST.
Module M18 := DF Z.
Module S18 : ST. Definition q := M18.q. End S18.
Definition g18i := S18.q.
Print Assumptions g18i.
(* alias of a functor application of a sealed-at-application *)
Module FTr (X : FT). Axiom a : nat. Definition q := a. End FTr.
Module M8 : ST := FTr Z.
Module M8a := M8.
Module S8a : ST. Definition q := M8a.q. End S8a.
Definition g8a := S8a.q.
Print Assumptions g8a.
