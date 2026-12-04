(* Row F208 (s) of misc/statement_report_functor.sh, in the library
   T.ArgSub. A reference a functor's body makes through its parameter reads
   the argument's own public declaration, not the parameter's type, even
   where the argument lies hidden in a sealed module. F1 (X1 : TM0), whose
   body reads X1.Sub.x0, is applied as Sub2 := F1 M0 to the argument
   M0 : TM0, which lies inside the sealed M2 : MT2. The report reads M0's
   own seal TM0, whose Sub : SubT gives x0 := 0, so it is closed. M0's
   implementation of Sub gives x0 a body that rests on the axiom ax0, which
   the sealing type MT2 hides from the environment, so Print Assumptions
   names T.ArgSub.M2.M0.Sub.ax0; the report does not, since it reads the
   argument's public declaration, not its implementation. *)
Set Printing Fully Qualified.
Module Type SubT. Definition x0 : nat := 0. End SubT.
Module Type TM0. Declare Module Sub : SubT. End TM0.
Module Type MT1. Parameter x1 : nat. End MT1.
Module F1 (X1 : TM0).
  Definition x1 := X1.Sub.x0.
End F1.
Module Type MT2. Declare Module Sub2 : MT1. End MT2.
Module M2 : MT2.
  Module M0 : TM0.
    Module Sub : SubT.
      Axiom ax0 : nat.
      Definition x0 := (fun _ : nat => 0) ax0.
    End Sub.
  End M0.
  Module Sub2 := F1 M0.
End M2.
Definition s := M2.Sub2.x1.
Print Assumptions s.
