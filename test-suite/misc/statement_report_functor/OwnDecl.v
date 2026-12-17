(* Rows F549 to F554 and F574 to F576 of misc/statement_report_functor.sh,
   library T.OwnDecl:
   a sealed owner whose implementation declares a submodule D with a type
   that gives Sub by an alias, DT's Module Sub := Ou.Sub, or by an identity
   application, DTI's Module Sub := IdS Ou.Sub, while the owner's type UD
   holds D : DTH, whose Sub : USUB declares FF with no body (mod_impl.mli
   states the rule at Functor_body's copy). The walk reaches Ou.Sub.FF
   through what D's type writes, and reads D and its Sub in UD, the type of
   the owner: FF is a copy.
   - F549 (a copy): Nd : UD declares D : DT, and Rd := Nd.D.Sub.FF Z names
     the field Rd.q that ST leaves without a body; Print Assumptions is
     closed (pinned).
   - F550 (a copy): Ni : UD declares D : DTI, and Ri := Ni.D.Sub.FF Z names
     Ri.q; Print Assumptions is closed (pinned).
   - F551 (not a copy): Nu, which is not sealed, declares D : DT, and
     Ru := Nu.D.Sub.FF Z names nothing.
   - F552 to F554: those three shapes with the axiom a in FF's body (Oua):
     the copies Rda and Ria name a and q, Print Assumptions a alone
     (pinned); Rua names a.
   - F574 to F576: those three shapes with an unsafe-fixpoint loop in FF's
     body (Ouf): the copies Rdf and Rif name q and the unsafe-fixpoint flag
     on loop, Print Assumptions the flag alone (pinned); Ruf names the flag
     alone. *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module IdS (X : USUB) := X.
Module Type DTH. Declare Module Sub : USUB. End DTH.
Module Type UD. Declare Module D : DTH. End UD.
Module Ou. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou.
Module Type DT. Module Sub := Ou.Sub. End DT.
Module Type DTI. Module Sub := IdS Ou.Sub. End DTI.
Module Nd : UD. Declare Module D : DT. End Nd.
Module Rd := Nd.D.Sub.FF Z.
Module Ni : UD. Declare Module D : DTI. End Ni.
Module Ri := Ni.D.Sub.FF Z.
Module Nu. Declare Module D : DT. End Nu.
Module Ru := Nu.D.Sub.FF Z.
Module Oua.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oua.
Module Type DTa. Module Sub := Oua.Sub. End DTa.
Module Type DTIa. Module Sub := IdS Oua.Sub. End DTIa.
Module Nda : UD. Declare Module D : DTa. End Nda.
Module Rda := Nda.D.Sub.FF Z.
Module Nia : UD. Declare Module D : DTIa. End Nia.
Module Ria := Nia.D.Sub.FF Z.
Module Nua. Declare Module D : DTa. End Nua.
Module Rua := Nua.D.Sub.FF Z.
Module Ouf.
  Module Sub.
    Module FF (X : FT) : ST.
      #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
      Definition q := loop 0.
    End FF.
  End Sub.
End Ouf.
Module Type DTf. Module Sub := Ouf.Sub. End DTf.
Module Type DTIf. Module Sub := IdS Ouf.Sub. End DTIf.
Module Ndf : UD. Declare Module D : DTf. End Ndf.
Module Rdf := Ndf.D.Sub.FF Z.
Module Nif : UD. Declare Module D : DTIf. End Nif.
Module Rif := Nif.D.Sub.FF Z.
Module Nuf. Declare Module D : DTf. End Nuf.
Module Ruf := Nuf.D.Sub.FF Z.
Definition f549 : nat := Rd.q.
Definition f550 : nat := Ri.q.
Definition f551 : nat := Ru.q.
Definition f552 : nat := Rda.q.
Definition f553 : nat := Ria.q.
Definition f554 : nat := Rua.q.
Definition f574 : nat := Rdf.q.
Definition f575 : nat := Rif.q.
Definition f576 : nat := Ruf.q.
Print Assumptions f549.
Print Assumptions f550.
Print Assumptions f551.
Print Assumptions f552.
Print Assumptions f553.
Print Assumptions f554.
Print Assumptions f574.
Print Assumptions f575.
Print Assumptions f576.
