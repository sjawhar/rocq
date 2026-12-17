(* Rows F686 and F688, the tester's P7a: R := O.Sub.G N applies a copy, the
   functor that the sealed owner O's type U declares in Sub with the type
   USUB, whose hidden implementation X0 writes Module K := Q while the
   copy's text ST declares K : QT. The kernel typed RK := R.K.FF N against
   R.K.FF as ST and QT give it, so RK is a copy too, decided on the path the
   application names, below the copy: f names RK.c, beside the axiom RK.qa
   that the hidden body reaches through Q.FF (F686), where Print Assumptions
   names RK.qa (pinned); g names the copy's field R.d (F688), where Print
   Assumptions, which reads X0's body, is closed (pinned). *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type CT. Parameter c : nat. End CT.
Module Type QT. Declare Module FF (X : ELT) : CT. End QT.
Module Q. Module FF (X : ELT) : CT. Axiom qa : nat. Definition c := qa. End FF. End Q.
Module Type ST. Declare Module K : QT. Parameter d : nat. End ST.
Module N. Definition t := 0. End N.
Module X0 (X : ELT) : ST. Module K := Q. Definition d := 0. End X0.
Module Type USUB. Declare Module G (X : ELT) : ST. End USUB.
Module Type U. Declare Module Sub : USUB. End U.
Module O : U. Module Sub. Module G := X0. End Sub. End O.
Module R := O.Sub.G N.
Module RK := R.K.FF N.
Definition f := RK.c.
Definition g := R.d.
Print Assumptions f.
Print Assumptions g.
