(* Rows F659 to F662: a copied field's declared type names the functor's
   parameter. The unread u names gax2; plain names neither. *)
Set Printing Fully Qualified.
Module Type E. Parameter p : nat. End E.
Module Z. Axiom p : nat. End Z.
Axiom gax2 : nat.
Module Type ST (X : E).
  Parameter helper : nat.
  Parameter t : (fun _ : nat => nat) X.p.
  Parameter u : (fun _ : nat => nat) gax2.
  Parameter plain : nat.
End ST.
Module Type SUB. Declare Module FF (X : E) : ST X. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U. Module Sub. Module FF (X : E) : ST X.
  Definition helper : nat := 0.
  Definition t : nat := 0.
  Definition u : nat := 0.
  Definition plain : nat := 0.
End FF. End Sub. End O.
Module Type OUT. Parameter vt : nat. Parameter vp : nat. End OUT.
Module Wrap (X : E) : OUT. Module N := O.Sub. Module R := N.FF X.
  Definition vt : nat := R.t. Definition vp : nat := R.plain.
End Wrap.
Module W := Wrap Z.
Definition st := W.vt.
Definition sp := W.vp.
Module N2 := O.Sub. Module R2 := N2.FF Z.
Definition sdt := R2.t.
Definition sdp := R2.plain.
Print Assumptions st.
Print Assumptions sp.
Print Assumptions sdt.
Print Assumptions sdp.
