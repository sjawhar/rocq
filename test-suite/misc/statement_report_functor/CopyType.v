(* R3 cross-family review at 117082b0: a copied field whose declared type names another field
   the copy leaves without a body (helper), or a global axiom (gax), behind a sealed application. *)
Module Type E. End E.
Module Z : E. End Z.
Axiom gax : nat.
Module Type ST.
  Parameter helper : nat.
  Parameter q : (fun _ : nat => nat) helper.
  Parameter r : (fun _ : nat => nat) gax.
End ST.
Module Type SUB. Declare Module FF (X : E) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U.
  Module Sub.
    Module FF (X : E) : ST.
      Definition helper : nat := 0.
      Definition q : nat := 0.
      Definition r : nat := 0.
    End FF.
  End Sub.
End O.
Module Type OUT. Parameter value : nat. Parameter value2 : nat. End OUT.
Module Wrap (X : E) : OUT.
  Module N := O.Sub.
  Module R := N.FF X.
  Definition value : nat := R.q.
  Definition value2 : nat := R.r.
End Wrap.
Module W := Wrap Z.
Definition s9 : nat := W.value.
Definition s9r : nat := W.value2.
(* the same with no enclosing sealed application *)
Module N2 := O.Sub.
Module R2 := N2.FF Z.
Definition s9d : nat := R2.q.
Definition s9dr : nat := R2.r.

Set Printing Fully Qualified.
Print Assumptions s9.
Print Assumptions s9r.
Print Assumptions s9d.
Print Assumptions s9dr.
