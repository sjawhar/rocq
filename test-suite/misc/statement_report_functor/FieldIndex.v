(* Row V15 of misc/statement_report_functor.sh: a small instance of the
   family that hides Q1 to Qn behind the type BT of Box, which exports
   n fields, with n = 6. Q0 holds Axiom ax, each Qi : S := Q(i-1) is sealed
   and wi := Qi.c; v5 and v6 read w5 and w6. The dedup key of each name
   reads Box's signature, whose fields Field_owner indexes by label once;
   the report names Box.Q0.ax in every order. *)
Set Printing Fully Qualified.
Module Type S. Parameter c : Prop. End S.
Module Type BT.
  Parameter w1 : Prop.
  Parameter w2 : Prop.
  Parameter w3 : Prop.
  Parameter w4 : Prop.
  Parameter w5 : Prop.
  Parameter w6 : Prop.
End BT.
Module Box : BT.
  Module Q0. Axiom ax : Prop. Definition c : Prop := ax. End Q0.
  Module Q1 : S := Q0.
  Module Q2 : S := Q1.
  Module Q3 : S := Q2.
  Module Q4 : S := Q3.
  Module Q5 : S := Q4.
  Module Q6 : S := Q5.
  Definition w1 : Prop := Q1.c.
  Definition w2 : Prop := Q2.c.
  Definition w3 : Prop := Q3.c.
  Definition w4 : Prop := Q4.c.
  Definition w5 : Prop := Q5.c.
  Definition w6 : Prop := Q6.c.
End Box.
Definition v5 : Prop := Box.w5.
Definition v6 : Prop := Box.w6.
Print Assumptions v5.
Print Assumptions v6.
