(* G12 in the layout of B32 (AlApp.v): M's seal FTA gives an opaque c whose proof
   rests on the axiom ax : False (witness 1), a transparent h := proj1_sig c, and
   d := ax; the implementation gives c the witness 0 and d := ax. The Fail line is
   the attempted proof of False that rests on the public declaration's c (it needs
   proj1_sig c = 1); pa is the row's own query shape; goal proves False from d. *)
Set Printing Fully Qualified.
Axiom ax : False.
Module Type T0. End T0.
Module A. End A.
Definition contra (c : {n : nat | n = 0 \/ False}) (u : proj1_sig c = 1) : False :=
  match proj2_sig c with
  | or_introl e =>
      match eq_trans (eq_sym e) u in _ = k
            return match k with O => True | S _ => False end with
      | eq_refl => I
      end
  | or_intror ff => ff
  end.
Module Type FT0.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := proj1_sig c.
  Definition d : False := ax.
End FT0.
Module F (X : T0) : FT0.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := proj1_sig c.
  Definition d : False := ax.
End F.
Module Type FTA.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 1. right. exact ax. Qed.
  Definition h : nat := proj1_sig c.
  Definition d : False := ax.
End FTA.
Module Type MSS. Declare Module Sub : FTA. Parameter y : nat. Parameter z : False. End MSS.
Module M : MSS.
  Module R := F A.
  Module Sub := R.
  Fail Definition bad : False := contra Sub.c eq_refl.
  Definition y : nat := Sub.h.
  Definition z : False := Sub.d.
End M.
Definition pa := M.y.
Definition goal : nat := match M.z return nat with end.
Theorem thm : exists n : nat, n = n.
Proof. exists pa. reflexivity. Qed.
