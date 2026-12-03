Set Printing Fully Qualified.
Set Default Timeout 60.
(* The sixth deep review's input (DeepReviewC2f, finding 1), the memo replay case: O.A.z is queried first, then O.y
   in the same run; each must name Ax, as a cold run of each does. *)
Axiom Ax : nat.
Module Type SCpub. Parameter l : nat. End SCpub.
Module Type SCin. Definition l : nat := (fun _ : nat => 0) Ax. End SCin.
Module Type SB2. Declare Module C : SCpub. End SB2.
Module Type SB. Declare Module C : SCin. End SB.
Module Type SA. Declare Module B : SB2. Parameter z : nat. End SA.
Module Type SO. Declare Module A : SA. Parameter y y' : nat. End SO.
Module O : SO.
  Module A : SA.
    Module B : SB. Module C : SCin. Definition l : nat := 0. End C. End B.
    Definition z : nat := B.C.l.
  End A.
  Definition y : nat := A.B.C.l + A.z.
  Definition y' : nat := A.z + A.B.C.l.
End O.
Print Assumptions O.A.z.
Print Assumptions O.y.
