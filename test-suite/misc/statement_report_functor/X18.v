(* G12 in the layout of B18 (OwnInd.v): the public type gives an opaque c whose proof
   rests on the axiom ax : False (witness 1), a transparent h := proj1_sig c, and
   d := ax; the implementation gives c the witness 0 and d := ax. The Fail line is
   the attempted proof of False that rests on the public declaration's c (it needs
   proj1_sig c = 1); pb (the honest query, F2's class) rests on no axiom -- its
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
Module Type S0. End S0.
Module Type ISIG.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 1. right. exact ax. Qed.
  Definition h : nat := proj1_sig c.
  Definition d : False := ax.
  Inductive t : Set := k : (fun _ : False => nat) ax -> t.
  Parameter y : nat.
  Parameter z : False.
End ISIG.
Module G (X : S0) : ISIG.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := proj1_sig c.
  Definition d : False := ax.
  Inductive t : Set := k : nat -> t.
  Fail Definition bad : False := contra c eq_refl.
  Definition y : nat := match k h with k n => n end.
  Definition z : False := d.
End G.
Module RG := G A.
Definition pb := RG.y.
Print Assumptions pb.
Definition goal : nat := match RG.z return nat with end.
Print Assumptions goal.
