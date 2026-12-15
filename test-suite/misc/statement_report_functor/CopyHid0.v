(* Rows F687 and F689, the tester's P7z: CopyHid.v's shape with
   Q.FF's c := 0. f names RK.c, the field the copy's text leaves without a
   body (F687), and g names R.d (F689), where Print Assumptions, which reads
   the hidden body, is closed (pinned). *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type CT. Parameter c : nat. End CT.
Module Type QT. Declare Module FF (X : ELT) : CT. End QT.
Module Q. Module FF (X : ELT) : CT. Definition c := 0. End FF. End Q.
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
