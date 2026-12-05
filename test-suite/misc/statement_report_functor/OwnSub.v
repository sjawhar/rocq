(* Rows F377 to F383 of misc/statement_report_functor.sh, library T.OwnSub:
   a sealed owner Na : UT whose own implementation gives Sub by an Include,
   an alias, an identity application or a hidden sibling of the unsealed Ou
   (mod_impl.mli states the rule at Functor_body's copy). UT declares Sub,
   so Sub is held only by UT's text, whatever the implementation gives for
   it, and R := Na.Sub.FF Z applies a copy of FF's declaration in UT: the
   walk follows the implementation's alias or application to read FF's
   body, and keeps Na on the path. Each copy names the field q that ST
   leaves without a body, beside the axiom the body reaches.
   - F377 (a copy): Na1 : UT. Include Ou. End Na1., whose Sub is the alias
     of Ou.Sub that the Include makes: R1 := Na1.Sub.FF Z names R1.q; Print
     Assumptions is closed (pinned).
   - F378 (a copy): the same through N1 := Na1.Sub: R1n := N1.FF Z names
     R1n.q; Print Assumptions is closed (pinned).
   - F379 (a copy): Na1a includes Oua, whose FF defines q from the axiom a:
     R1a := Na1a.Sub.FF Z names R1a.a and R1a.q; Print Assumptions names
     R1a.a (pinned).
   - F380 (a copy): Na2 writes Module Sub := Ou.Sub: R2 names R2.q.
   - F381 (a copy): Na3 writes Module Sub := IdS Ou.Sub: R3 names R3.q.
   - F382 (a copy): Na4 writes Module Sub := Hid, with a sibling Hid that
     UT does not declare: R4 names R4.q.
   - F383 (not a copy): Nu. Include Ou. End Nu., which is not sealed, so
     its Sub is linked to Ou.Sub and the walk reads Ou's FF in the
     environment: Ru := Nu.Sub.FF Z names nothing; Print Assumptions is
     closed.
   Print Assumptions is closed for F380 to F382 (pinned). *)
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.
Module Ou. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou.
Module Oua. Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub. End Oua.
Module IdS (X : USUB) := X.
Module Na1 : UT. Include Ou. End Na1.
Module R1 := Na1.Sub.FF Z.
Module N1 := Na1.Sub.
Module R1n := N1.FF Z.
Module Na1a : UT. Include Oua. End Na1a.
Module R1a := Na1a.Sub.FF Z.
Module Na2 : UT. Module Sub := Ou.Sub. End Na2.
Module R2 := Na2.Sub.FF Z.
Module Na3 : UT. Module Sub := IdS Ou.Sub. End Na3.
Module R3 := Na3.Sub.FF Z.
Module Na4 : UT.
  Module Hid. Module FF (X : FT) : ST. Definition q := 0. End FF. End Hid.
  Module Sub := Hid.
End Na4.
Module R4 := Na4.Sub.FF Z.
Module Nu. Include Ou. End Nu.
Module Ru := Nu.Sub.FF Z.

Definition f377 : nat := R1.q.
Definition f378 : nat := R1n.q.
Definition f379 : nat := R1a.q.
Definition f380 : nat := R2.q.
Definition f381 : nat := R3.q.
Definition f382 : nat := R4.q.
Definition f383 : nat := Ru.q.
Print Assumptions f377.
Print Assumptions f378.
Print Assumptions f379.
Print Assumptions f380.
Print Assumptions f381.
Print Assumptions f382.
Print Assumptions f383.
