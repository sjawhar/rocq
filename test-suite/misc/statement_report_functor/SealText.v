(* Rows F675 to F678: a module sealed by ascribing an application of a
   declared functor (DF, whose type USD declares G with no body; for F678
   DH, below), while the sealing type's text gives G otherwise. Print
   Assumptions reads O := DF N through DF's type and names R.q. The sealing
   text aliases G to X0, whose
   q is an opaque proof (F675, f); gives G a body whose q is opaque
   (F676, fb); or declares G with a type GT whose q is opaque (F677, fc):
   the kernel compares an opaque q by its type alone, so none of these ties
   G to the text. A body whose q is transparent, Definition q := 0, the
   kernel refuses at the ascription. F678 (f2) seals O2 := DH N by U, whose
   text aliases H to X1, whose body aliases G to Y0, while DH's type
   declares H : FD and FD declares G : FUN with no link. *)
Set Printing Fully Qualified.
Module Type ELT. Parameter t : nat. End ELT.
Module Type ST. Parameter q : nat. End ST.
Module N. Definition t := 0. End N.
Module X0 (X : ELT). Lemma q : nat. Proof. exact 0. Qed. End X0.
Module Type USG. Module G := X0. End USG.
Module Type USD. Declare Module G (X : ELT) : ST. End USD.
Declare Module DF (Y : ELT) : USD.
Module O : USG := DF N.
Module R : ST := O.G N.
Definition f : nat := R.q.
Module Type USGb. Module G (X : ELT). Lemma q : nat. Proof. exact 0. Qed. End G. End USGb.
Module Ob : USGb := DF N.
Module Rb : ST := Ob.G N.
Definition fb : nat := Rb.q.
Module Type GT (X : ELT). Lemma q : nat. Proof. exact 0. Qed. End GT.
Module Type USGc. Declare Module G : GT. End USGc.
Module Oc : USGc := DF N.
Module Rc : ST := Oc.G N.
Definition fc : nat := Rc.q.
Module Type FUN (X : ELT). Parameter q : nat. End FUN.
Module Y0 (X : ELT) : ST. Definition q := 0. End Y0.
Module X1 (Y : ELT). Module G := Y0. End X1.
Module Type FD (Y : ELT). Declare Module G : FUN. End FD.
Module Type U. Module H := X1. End U.
Module Type USH. Declare Module H : FD. End USH.
Declare Module DH (Y : ELT) : USH.
Module O2 : U := DH N.
Module R2 := O2.H N.
Module Rg := R2.G N.
Definition f2 : nat := Rg.q.
Print Assumptions f.
Print Assumptions fb.
Print Assumptions fc.
Print Assumptions f2.
