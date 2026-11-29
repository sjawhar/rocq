(* misc/rocqchk_forged_name_parts.sh forges the second Const leaf d or Ind
   leaf unit of the proof of target or M.target, or the second Construct leaf
   tt of the proof of target_tt: the leaf keeps its user name and gets the
   canonical name of c or unit2, which others names. M.target is the proof of
   F.target read under the substitution of the functor application. *)
Declare ML Module "rocq-runtime.plugins.ltac".
Set Default Proof Mode "Classic".
Unset Elimination Schemes.

Inductive unit : Set := tt : unit.
Inductive unit2 : Set := tt2 : unit2.
Inductive pair (A B : Set) : Set :=
| mkpair : forall (_ : A) (_ : B), pair A B.

Definition d : unit := tt.
Definition c : unit := tt.
Definition others : pair unit unit2 := mkpair unit unit2 c tt2.

Lemma target : pair unit unit.
Proof. exact (mkpair unit unit d d). Qed.

Lemma target_tt : pair unit unit.
Proof. exact (mkpair unit unit tt tt). Qed.

Module Type T.
End T.
Module N.
End N.
Module F (X : T).
  Lemma target : pair unit unit.
  Proof. exact (mkpair unit unit d d). Qed.
End F.
Module M := F N.
