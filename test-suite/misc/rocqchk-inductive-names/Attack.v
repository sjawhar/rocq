Unset Elimination Schemes.

Inductive False : Prop := .
Inductive True : Prop := I : True.
Inductive nat : Set := O : nat.

(* g O is True and A.g O is False; ref_Ag mentions A.g and False so that
   forge.ml takes their kernel names from this library. *)
Definition g (_ : nat) : Prop := True.
Module A.
  Definition g (_ : nat) : Prop := False.
End A.
Definition ref_Ag : Prop := forall _ : A.g O, False.

Inductive T : Set := K : forall _ : g O, T.
Definition boom : True := match K I return True with K h => h end.

Set Primitive Projections.
Record R : Set := Build_R { f : g O }.
Definition boom_r : True := (Build_R I).(f).

(* The parameter x : g O puts g in P's mind_params_ctxt, mind_arity_ctxt and
   mind_user_arity. KP's argument types are a match and a beta-redex over the
   projection (Build_R I).(f), so that P's stored mind_nf_lc keeps a Case and
   a Proj node. *)
Inductive P (x : g O) : Set :=
  KP : forall (_ : match O with O => True end) (_ : (fun _ : g O => True) (Build_R I).(f)),
    P x.
