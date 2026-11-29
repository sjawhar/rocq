Unset Elimination Schemes.

Inductive False : Prop := .
Inductive True : Prop := I : True.
Inductive nat : Set :=
| O : nat
| S : forall _ : nat, nat.

(* As u5/U5.v without boom: no term built with K, so a forged mind_user_lc
   (which types K) is the only change the checker sees. *)
Definition g (_ : nat) : Prop := True.
Module A.
  Definition g (_ : nat) : Prop := False.
End A.
Definition ref_Ag : Prop := forall _ : A.g O, False.

Inductive T : Set := K : forall _ : g O, T.
