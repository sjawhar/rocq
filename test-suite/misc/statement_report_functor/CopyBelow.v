(* Rows F679 to F681: R := O.Sub.FF N applies a copy, the functor that the
   sealed owner O's type U declares in Sub with the type FT, and FT and O's
   hidden FF both write G := X0. Nothing the walk found for that
   application stands for an implementation below it, so R2 := R.G N is a
   copy too, read in FT, and f names R2.q (F679), where Print Assumptions,
   which reads X0's body, is closed (pinned). So do R.G read through the
   alias Ra := R (F680) and through the identity application Ri := Id R
   (F681), which takes the kind of R. *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type ST. Parameter q : nat. End ST.
Module N. Definition t := 0. End N.
Module X0 (X : ELT) : ST. Definition q := 0. End X0.
Module Type FT (X : ELT). Module G := X0. End FT.
Module Type FTN. Module G := X0. End FTN.
Module Type U. Module Sub. Declare Module FF : FT. End Sub. End U.
Module O : U. Module Sub. Module FF (X : ELT). Module G := X0. End FF. End Sub. End O.
Module R := O.Sub.FF N.
Module R2 := R.G N.
Definition f : nat := R2.q.
Module Ra := R.
Module R2a := Ra.G N.
Definition fa : nat := R2a.q.
Module Id (X : FTN) := X.
Module Ri := Id R.
Module R2i := Ri.G N.
Definition fi : nat := R2i.q.
Print Assumptions f.
Print Assumptions fa.
Print Assumptions fi.
