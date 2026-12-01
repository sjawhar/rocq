(* G12 in the layout of B17 (SubK.v): the public type gives an opaque c whose proof
   rests on the axiom ax : False (witness 1), a transparent h := proj1_sig c, and
   d := ax; the implementation gives c the witness 0 and d := ax. The Fail line is
   the attempted proof of False that rests on the public declaration's c (it needs
   proj1_sig c = 1); pe (the honest query, F2's class) rests on no axiom -- its
   value is the implementation's proj1_sig (exist 0 ...), and Print Assumptions
   names ax only through the module type's opaque lemma, which the kernel checked
   the implementation's c against by type alone and which the implementation does
   not rest on; goal names ax at the head, through the implementation's d := ax. *)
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
Module Type S0.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 1. right. exact ax. Qed.
  Definition h : nat := proj1_sig c.
  Definition d : False := ax.
  Parameter y : nat.
  Parameter z : False.
End S0.
Module Type TS. Declare Module Sub : S0. End TS.
Module Ms : TS.
  Module Sub.
    Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
    Definition h : nat := proj1_sig c.
    Definition d : False := ax.
    Fail Definition bad : False := contra c eq_refl.
    Definition y : nat := h.
    Definition z : False := d.
  End Sub.
End Ms.
Module Type FR. Declare Module Sub : S0. End FR.
Module F (X : S0) : FR. Module Sub := X. End F.
Module R := F Ms.Sub.
Definition pe := R.Sub.y.
Print Assumptions pe.
Definition goal : nat := match R.Sub.z return nat with end.
Print Assumptions goal.
