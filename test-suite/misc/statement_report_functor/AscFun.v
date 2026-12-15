(* Rows F663 to F669: an application of a functor that is itself ascribed a
   functor type, an alias such as Module F : SET := FuncDict. The kernel
   records the alias as F's implementation (kernel/mod_typing.ml,
   finalize_module_alg), and Print Assumptions follows it. A functor ascribed
   a type is no sealed owner: the walk decides where it is declared, then at
   the functor its expression reaches; the application is a copy where either
   is one. Each statement is a nat, as the test's -compare theorems need.
   - F663 to F666, the shape of test-suite/modules/Przyklad.v: SetNat :=
     F Nat reads FuncDict's body. sadd, sfind, sT and szero, which reach
     SetNat.add, SetNat.find, SetNat.T and no_zero_in_empty, name no axiom,
     as Print Assumptions finds them; sadd and szero reach eq and name its
     indices-not-mattering flag, which Print Assumptions does not print.
   - F667: Fm : SIG := Impl, S := Fm N; thm := S.f is closed.
   - F668: the same through Impla, whose f rests on its axiom a: thma names
     Sa.a, as Print Assumptions does.
   - F669: Gfi : FUN := Oi.Sub.FF, whose target is a functor that the type
     UT of the sealed Oi declares, so the application stays a copy: fcopy
     names Rgfi.q, the field ST leaves without a body, beside Rgfi.a, the
     axiom Oi's hidden FF reaches; Print Assumptions names Rgfi.a
     (pinned). *)
Set Printing Fully Qualified.

Definition ifte (T : Set) (A B : Prop) (s : {A} + {B})
  (th el : T) := if s then th else el.

Arguments ifte : default implicits.

Lemma Reflexivity_provable :
  forall (A : Set) (a : A) (s : {a = a} + {a <> a}),
  exists x : _, s = left _ x.
Proof.
  intros. elim s.
  - intro x. split with x; reflexivity.
  - intro. absurd (a = a); auto.
Qed.

Lemma Disequality_provable :
  forall (A : Set) (a b : A),
  a <> b -> forall s : {a = b} + {a <> b}, exists x : _, s = right _ x.
Proof.
  intros. elim s.
  - intro. absurd (a = b); auto.
  - intro. split with b0; reflexivity.
Qed.

Module Type ELEM.
  Parameter T : Set.
  Parameter eq_dec : forall a a' : T, {a = a'} + {a <> a'}.
End ELEM.

Module Type SET (Elt : ELEM).
  Parameter T : Set.
  Parameter empty : T.
  Parameter add : Elt.T -> T -> T.
  Parameter find : Elt.T -> T -> bool.
  Axiom find_empty_false : forall e : Elt.T, find e empty = false.
  Axiom find_add_true : forall (s : T) (e : Elt.T), find e (add e s) = true.
  Axiom find_add_false :
    forall (s : T) (e e' : Elt.T), e <> e' -> find e (add e' s) = find e s.
End SET.

Module FuncDict (E : ELEM).
  Definition T := E.T -> bool.
  Definition empty (e' : E.T) := false.
  Definition find (e' : E.T) (s : T) := s e'.
  Definition add (e : E.T) (s : T) (e' : E.T) :=
    ifte (E.eq_dec e e') true (find e' s).
  Lemma find_empty_false : forall e : E.T, find e empty = false.
  Proof. auto. Qed.
  Lemma find_add_true : forall (s : T) (e : E.T), find e (add e s) = true.
  Proof.
    intros. unfold find, add.
    elim (Reflexivity_provable _ _ (E.eq_dec e e)).
    intros. rewrite H. auto.
  Qed.
  Lemma find_add_false :
    forall (s : T) (e e' : E.T), e <> e' -> find e (add e' s) = find e s.
  Proof.
    intros. unfold add, find.
    cut (exists x : _, E.eq_dec e' e = right _ x).
    - intros. elim H0. intros. rewrite H1. unfold ifte. reflexivity.
    - apply Disequality_provable. auto.
  Qed.
End FuncDict.

Module F : SET := FuncDict.

Module Nat.
  Definition T := nat.
  Lemma eq_dec : forall a a' : T, {a = a'} + {a <> a'}.
  Proof. decide equality. Qed.
End Nat.

Module SetNat := F Nat.

Lemma no_zero_in_empty : SetNat.find 0 SetNat.empty = false.
Proof. apply SetNat.find_empty_false. Qed.

Definition sadd : nat := let _ := SetNat.add in 0.
Definition sfind : nat := let _ := SetNat.find in 0.
Definition sT : nat := let _ := SetNat.T in 0.
Definition szero : nat := let _ := no_zero_in_empty in 0.

Module Type ELT. Parameter t : nat. End ELT.
Module Type SIG (X : ELT). Parameter f : nat. End SIG.
Module N. Definition t := 0. End N.
Module Impl (X : ELT). Definition f := X.t. End Impl.
Module Fm : SIG := Impl.
Module S := Fm N.
Definition thm : nat := S.f.
Module Impla (X : ELT). Axiom a : nat. Definition f := a. End Impla.
Module Fa : SIG := Impla.
Module Sa := Fa N.
Definition thma : nat := Sa.f.

Module Type ST. Parameter q : nat. End ST.
Module Type USUB. Declare Module FF (X : ELT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.
Module Oi : UT.
  Module Sub. Module FF (X : ELT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oi.
Module Type FUN (X : ELT). Parameter q : nat. End FUN.
Module Gfi : FUN := Oi.Sub.FF.
Module Rgfi := Gfi N.
Definition fcopy : nat := Rgfi.q.

Print Assumptions sadd.
Print Assumptions sfind.
Print Assumptions sT.
Print Assumptions szero.
Print Assumptions thm.
Print Assumptions thma.
Print Assumptions fcopy.
