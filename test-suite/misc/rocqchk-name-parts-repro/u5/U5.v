Unset Elimination Schemes.

Inductive False : Prop := .
Inductive True : Prop := I : True.
Inductive nat : Set :=
| O : nat
| S : forall _ : nat, nat.

(* g O is True and A.g O is False; ref_Ag mentions A.g and False so the
   forger takes their kernel names from this library. *)
Definition g (_ : nat) : Prop := True.
Module A.
  Definition g (_ : nat) : Prop := False.
End A.
Definition ref_Ag : Prop := forall _ : A.g O, False.

Inductive T : Set := K : forall _ : g O, T.
Definition boom : True := match K I return True with K h => h end.
