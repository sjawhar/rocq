(* Rows F152 (f152) to F154 (f154) of misc/statement_report_functor.sh, in
   the library T.AppIn: a plain sealed module declares the application
   R := F A, whose sealing type FT gives c the body (fun _ => 0) ax while F's
   body gives it 0, and the module's type shows R (or the alias Sub := R), so
   the environment holds R.c as FT gives it. A term of the module (F152), of
   its submodule N (F153), or one that names R through the alias Sub := R in
   the module (F154) was typed against R's public declaration, not against
   F's body, although it lies inside the module that declares R: the report
   reads that declaration and names T.AppIn.ax, as Print Assumptions does.
   Where the module's type hides R, the environment holds no R.c, and the
   term was still typed against R's declaration in scope, FT: the report
   names the axiom, while Print Assumptions reads F's body and is closed
   (row F199, HidApp.v). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.
Module Type FT. Definition c : nat := (fun _ : nat => 0) ax. End FT.
Module F (X : T0) : FT. Definition c : nat := 0. End F.
Module Type MSR. Declare Module R : FT. Parameter y : nat. End MSR.
Module Type MSS. Declare Module Sub : FT. Parameter y : nat. End MSS.

(* F152: the term in M *)
Module M : MSR. Module R := F A. Definition y : nat := R.c. End M.
Definition f152 := M.y.
Print Assumptions f152.

(* F153: the term in M3's submodule N *)
Module M3 : MSR.
  Module R := F A.
  Module N. Definition y : nat := R.c. End N.
  Definition y : nat := N.y.
End M3.
Definition f153 := M3.y.
Print Assumptions f153.

(* F154: the term names R through the alias Sub := R in M4 *)
Module M4 : MSS. Module R := F A. Module Sub := R. Definition y : nat := Sub.c. End M4.
Definition f154 := M4.y.
Print Assumptions f154.
