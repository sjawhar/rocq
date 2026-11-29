Unset Elimination Schemes.

Inductive False : Prop := .
Inductive True : Prop := I : True.

(* The field of R is True and the field of R2 is False. forge.ml takes the
   names of R2 and False from the type of f2. *)
Set Primitive Projections.
Record R : Set := Build_R { f : True }.
Record R2 : Set := Build_R2 { f2 : False }.

Definition boom : True := (Build_R I).(f).
