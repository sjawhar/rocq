(* Row V10 of misc/statement_report_functor.sh, in the library T.DeclSub:
   M3 : MT0 := D.Sub, where the declared module D's type writes
   Sub := P.Sub0 and P : OT0S := P0 seals Sub0, whose x0 rests on P0's f0,
   a fixpoint whose guard check is bypassed. No functor application is
   read. The walk of M3 stops at D.Sub, which the reading holds as the alias
   P.Sub0, followed to P0.Sub0 once P's walk is known to take no step; P is
   resolved there on demand, so s := M3.x0 and s2 := M3.In.y, each alone and
   in both orders, give the same lines, whichever statement first reads M3's
   fields. *)
Set Printing Fully Qualified.
Module Type IT. Parameter y : nat. End IT.
Module Type MT0. Parameter x0 : nat. Declare Module In : IT. End MT0.
Module Type OT0S. Lemma f0 : nat -> nat. Proof. exact (fun n => n). Qed. Declare Module Sub0 : MT0. End OT0S.
Module P0.
  #[bypass_check(guard)] Fixpoint f0 (n : nat) : nat := match n with O => O | S _ => f0 n end.
  Module Sub0.
    Definition x0 : nat := (fun _ : f0 O = O => O) eq_refl.
    Module In. Definition y : nat := 0. End In.
  End Sub0.
End P0.
Module P : OT0S := P0.
Module Type DT. Module Sub := P.Sub0. End DT.
Declare Module D : DT.
Module M3 : MT0 := D.Sub.
Definition s := M3.x0.
Definition s2 := M3.In.y.
Print Assumptions s.
Print Assumptions s2.
