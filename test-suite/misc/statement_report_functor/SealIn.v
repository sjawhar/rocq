(* Rows F158 (f158) to F162 (f162) of misc/statement_report_functor.sh, in
   the library T.SealIn: a module K sealed by KT inside a functor's body,
   named by a term of that body, read through the application O := Outer A.
   The term was typed against KT, not against K, so the report reads K's
   objects as KT, which the environment holds, gives them, as Print
   Assumptions does: a constant KT defines from an axiom (F158: T.SealIn.ax),
   an opaque lemma of KT over a fixpoint whose guard check K's
   implementation bypasses (F159: closed), and a constructor whose type KT
   gives from an axiom (F160: T.SealIn.ax). Two controls: F161 is F159 with
   K unsealed, whose implementation the term was typed against, so the
   report names the flag where Print Assumptions is closed (pinned); F162 is
   F158 with no application, a plain sealed module Ms : TS, where nothing
   changes (r-same): the report is closed, where Print Assumptions names
   T.SealIn.ax (pinned). *)
Set Printing Fully Qualified.
Axiom ax : nat.
Module Type T0. End T0.
Module A. End A.

(* F158 *)
Module Type KT. Definition g : nat := (fun _ : nat => 0) ax. End KT.
Module Type TS. Declare Module K : KT. Parameter t : nat. End TS.
Module Outer (Y : T0) : TS.
  Module K : KT. Definition g : nat := 0. End K.
  Definition t : nat := K.g.
End Outer.
Module O1 := Outer A.
Definition f158 := O1.t.
Print Assumptions f158.

(* F159 *)
Module Type KTf. Lemma g : nat -> nat. Proof. exact (fun n => n). Qed. End KTf.
Module Type TSf. Declare Module K : KTf. Parameter t : nat. End TSf.
Module Outerf (Y : T0) : TSf.
  Module K : KTf.
    #[bypass_check(guard)]
    Fixpoint g (n : nat) {struct n} : nat := match n with O => O | S _ => g n end.
  End K.
  Definition t : nat := K.g 0.
End Outerf.
Module O1f := Outerf A.
Definition f159 := O1f.t.
Print Assumptions f159.

(* F160 *)
Module Type KTi. Inductive I : Set := c : (fun _ : nat => nat) ax -> I. End KTi.
Module Type TSi. Declare Module K : KTi. Parameter t : nat. End TSi.
Module Outeri (Y : T0) : TSi.
  Module K : KTi. Inductive I : Set := c : nat -> I. End K.
  Definition t : nat := match K.c 0 with K.c n => n end.
End Outeri.
Module O1i := Outeri A.
Definition f160 := O1i.t.
Print Assumptions f160.

(* F161: F159 with K unsealed *)
Module Outeru (Y : T0) : TSf.
  Module K.
    #[bypass_check(guard)]
    Fixpoint g (n : nat) {struct n} : nat := match n with O => O | S _ => g n end.
  End K.
  Definition t : nat := K.g 0.
End Outeru.
Module O1u := Outeru A.
Definition f161 := O1u.t.
Print Assumptions f161.

(* F162: F158 with no application *)
Module Ms : TS.
  Module K : KT. Definition g : nat := 0. End K.
  Definition t : nat := K.g.
End Ms.
Definition f162 := Ms.t.
Print Assumptions f162.
