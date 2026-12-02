(* Rows F260 to F265 of misc/statement_report_functor.sh, library T.Copy:
   a functor that a copy of a type holds (dispatch://BET-1404, r-join (c),
   the architect's decision
   dispatch://BET-1404/comment/c72412ba-4f5b-432b-aefd-4bfa2c7598cb). The type
   USUB writes the functor FF (X : FT) : ST, whose result ST leaves q without
   a body; a sealed O : UT holds the hidden Sub.FF. An alias (Ni, Nii), an
   identity application (Nid) or an ascription (Nai, Naii) of O.Sub copies
   USUB, so N.FF is the abstract functor USUB writes, with no link to O's own
   Sub.FF, while the walk reads O's hidden Sub.FF for the application N.FF Z.
   The report names the field USUB leaves without a body, q, as an assumption,
   as the base does, and also what the hidden implementation reaches:
   - Ai (Oi closed, q := 0): Ai.q alone; Print Assumptions is closed, which
     names too little (pinned).
   - Aii (Oii, q := a from Axiom a): Aii.q and Aii.a; Print Assumptions names
     T.Copy.Aii.a (pinned, a name less than the report).
   - Aid (identity application Nid := IdU Oii.Sub): Aid.q and Aid.a.
   - Bai (ascription Nai : USUB := Oi.Sub, closed): Bai.q alone; closed.
   - Baii (ascription Naii : USUB := Oii.Sub): Baii.q and Baii.a.
   Au is the control: Ou is not sealed, so Nu := Ou.Sub copies no type, the
   environment holds Nu.FF with its implementation, and the report names
   Au.a alone, as Print Assumptions does (required, not pinned). *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.

Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.

Module Oi : UT.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Oi.
Module Ni := Oi.Sub.
Module Ai := Ni.FF Z.

Module Oii : UT.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oii.
Module Nii := Oii.Sub.
Module Aii := Nii.FF Z.

Module Ou.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Ou.
Module Nu := Ou.Sub.
Module Au := Nu.FF Z.

Module IdU (X : USUB) := X.
Module Nid := IdU Oii.Sub.
Module Aid := Nid.FF Z.

Module Nai  : USUB := Oi.Sub.
Module Bai  := Nai.FF Z.
Module Naii : USUB := Oii.Sub.
Module Baii := Naii.FF Z.

Definition f260 : nat := Ai.q.
Definition f261 : nat := Aii.q.
Definition f262 : nat := Aid.q.
Definition f263 : nat := Bai.q.
Definition f264 : nat := Baii.q.
Definition f265 : nat := Au.q.
Print Assumptions f260.
Print Assumptions f261.
Print Assumptions f262.
Print Assumptions f263.
Print Assumptions f264.
Print Assumptions f265.
