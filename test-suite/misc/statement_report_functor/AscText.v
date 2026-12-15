(* Rows F670 and F671: a sealed owner's type gives a functor as an alias
   of X0, with a type (Module G : FUN := X0, F670) or without one
   (Module G := X0, F671), while the owner's Sub is an application of the
   declared functor DF, whose type USD declares G with no body. The walk
   reads no implementation of Og.Sub.G and finds it in the environment
   alone, which holds the owner's type: that entry confirms no link to X0,
   so the application is a copy and fg names Rg.q, as Print Assumptions
   does through DF's type. *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type ST. Parameter q : nat. End ST.
Module Type FUN (X : ELT). Parameter q : nat. End FUN.
Module N. Definition t := 0. End N.
Module X0 (X : ELT) : ST. Definition q := 0. End X0.
Module Type USG. Module G : FUN := X0. End USG.
Module Type USG2. Module G := X0. End USG2.
Module Type USD. Declare Module G : FUN. End USD.
Module Type UG. Declare Module Sub : USG. End UG.
Module Type UG2. Declare Module Sub : USG2. End UG2.
Declare Module DF (Y : ELT) : USD.
Module Og : UG. Module Sub := DF N. End Og.
Module Rg := Og.Sub.G N.
Definition fg : nat := Rg.q.
Module Og2 : UG2. Module Sub := DF N. End Og2.
Module Rg2 := Og2.Sub.G N.
Definition fg2 : nat := Rg2.q.
Print Assumptions fg.
Print Assumptions fg2.
