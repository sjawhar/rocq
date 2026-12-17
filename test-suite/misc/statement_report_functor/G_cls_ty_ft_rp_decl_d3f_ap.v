(* Row G54 (f) of misc/statement_report_functor.sh: the type UD writes the
   typed functor alias Gf : FUN := D2.Gk, and the declared D2's type writes
   Gk : FUN := Y.Gq; the kernel checks neither. O : OT := Fu A, where Fu's
   body declares D : UD; S0 := O.D.Gf B and S := S0.N.G B. S.M.c is Za.p,
   where Za := Ga B is a sealed application whose p := ax.
   Each statement names, as kernel constants, what Print Assumptions names: f reads below at top level,
   fw in a functor body applied elsewhere. *)
Set Printing Fully Qualified.
Module Type ELT. End ELT.
Module B. End B.
Module A. End A.
Axiom ax : nat.
Module Type PT. Parameter p : nat. End PT.
Module Ga (X : ELT) : PT. Definition p := ax. End Ga.
Module Za := Ga B.
Module Type CT. Parameter c : nat. End CT.
Module Type GT3. Declare Module M : CT. End GT3.
Module Type NT3. Declare Module G (W : ELT) : GT3. End NT3.
Module Type MT. Declare Module N : NT3. End MT.
Module Type FUN (X : ELT). Declare Module N : NT3. End FUN.
Module Hq (Z : ELT). Module Gq (X : ELT) : MT. Module N. Module G (W : ELT). Module M. Definition c := Za.p. End M. End G. End N. End Gq. End Hq.
Module Y := Hq B.
Module Type UD2. Module Gk : FUN := Y.Gq. End UD2.
Declare Module D2 : UD2.
Module Type UD. Module Gf : FUN := D2.Gk. End UD.
Module Type OT. Declare Module D : UD. End OT.
Module Fu (X : ELT). Declare Module D : UD. End Fu.
Module O : OT := Fu A.
Module S0 := O.D.Gf B.
Module S := S0.N.G B.
Module Wr (X : ELT).
Module S := S0.N.G B.
Definition k := S.M.c.
End Wr.
Module W := Wr B.
Definition f : nat := S.M.c.
Definition fw : nat := W.k.
Print Assumptions f.
Print Assumptions fw.
