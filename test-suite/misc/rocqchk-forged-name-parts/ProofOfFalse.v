(* misc/rocqchk_forged_name_parts.sh replaces the axiom T by a definition
   with the body of R and the type of R, whose second leaf named f gets the
   canonical name of g. Typed as f, that leaf makes T well typed; compared by
   its canonical name, it makes T's type the one disc expects, so boom is a
   closed proof of False. *)
Unset Elimination Schemes.

Inductive False : Prop := .
Inductive True : Prop := I : True.
Inductive nat : Set :=
| O : nat
| S : forall _ : nat, nat.
Inductive eq (A : Set) (x : A) : forall _ : A, Prop :=
| eq_refl : eq A x x.

Definition f (_ : nat) : nat := O.
Definition g (_ : nat) : nat := S O.
Definition R : eq nat (f O) (f O) := eq_refl nat (f O).
Axiom T : eq nat (f O) (g O).
Definition disc (H : eq nat (f O) (g O)) : False :=
  match H in eq _ _ y return (match y with O => True | S _ => False end) with
  | eq_refl _ _ => I
  end.
Definition boom : False := disc T.
