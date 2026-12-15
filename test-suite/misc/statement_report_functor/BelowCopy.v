(* Rows F672 to F674: an application below the application of a functor
   declared with no body. Rg2 applies Og2.Sub.G, which the owner's type
   gives as an alias of X0 while the owner's Sub applies the declared
   functor DF, whose type USD declares G : FUN with no body; the walk reads
   Og2.Sub through DF's type, so Rg2 is held only by FUN. FUN declares
   H : FH with no link, so Rh := Rg2.H N is held only by FH too, although
   X0's body and its type ST both write H as an alias of Fh, whose c is 0:
   fh names Rh.c, as Print Assumptions does (F672, ST writes
   H : FH := Fh; F673, H := Fh). F674 goes one application further down,
   through DFk: FHK, the type FUNk gives H, declares K : FK with no link
   while Fhk's body and its type KT alias K to Fk, and fk names Rk.c,
   where Rk := Rhk.K N. *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type CT. Parameter c : nat. End CT.
Module N. Definition t := 0. End N.
Module Type FH (X : ELT). Parameter c : nat. End FH.
Module Fh (X : ELT) : CT. Definition c := 0. End Fh.
Module Type ST. Module H : FH := Fh. End ST.
Module Type STb. Module H := Fh. End STb.
Module Type FUN (X : ELT). Declare Module H : FH. End FUN.
Module X0 (X : ELT) : ST. Module H := Fh. End X0.
Module X0b (X : ELT) : STb. Module H := Fh. End X0b.
Module Type USG2. Module G := X0. End USG2.
Module Type USG2b. Module G := X0b. End USG2b.
Module Type USD. Declare Module G : FUN. End USD.
Module Type UG2. Declare Module Sub : USG2. End UG2.
Module Type UG2b. Declare Module Sub : USG2b. End UG2b.
Declare Module DF (Y : ELT) : USD.
Module Og2 : UG2. Module Sub := DF N. End Og2.
Module Rg2 := Og2.Sub.G N.
Module Rh := Rg2.H N.
Definition fh : nat := Rh.c.
Module Og2b : UG2b. Module Sub := DF N. End Og2b.
Module Rg2b := Og2b.Sub.G N.
Module Rhb := Rg2b.H N.
Definition fhb : nat := Rhb.c.
Module Type FK (X : ELT). Parameter c : nat. End FK.
Module Fk (X : ELT) : CT. Definition c := 0. End Fk.
Module Type KT. Module K : FK := Fk. End KT.
Module Type FHK (X : ELT). Declare Module K : FK. End FHK.
Module Fhk (X : ELT) : KT. Module K := Fk. End Fhk.
Module Type STk. Module H : FHK := Fhk. End STk.
Module Type FUNk (X : ELT). Declare Module H : FHK. End FUNk.
Module X0k (X : ELT) : STk. Module H := Fhk. End X0k.
Module Type USG2k. Module G := X0k. End USG2k.
Module Type USDk. Declare Module G : FUNk. End USDk.
Module Type UG2k. Declare Module Sub : USG2k. End UG2k.
Declare Module DFk (Y : ELT) : USDk.
Module Og2k : UG2k. Module Sub := DFk N. End Og2k.
Module Rg2k := Og2k.Sub.G N.
Module Rhk := Rg2k.H N.
Module Rk := Rhk.K N.
Definition fk : nat := Rk.c.
Print Assumptions fh.
Print Assumptions fhb.
Print Assumptions fk.
