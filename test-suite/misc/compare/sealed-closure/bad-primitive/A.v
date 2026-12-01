(* A primitive, a symbol and a primitive literal in a reached sealed
   implementation, used by nothing: MP is M1's implementation with Primitive
   p := #int63_add, Symbol s : nat and Definition d := 1%uint63 added. thm
   is a correct proof whose term names MP.u. The closure walks every
   declaration of MP's implementation and names Top.A.MP.p, Top.A.MP.s and
   the primitive type int. The config permits int, but MP.p and MP.s are
   hidden fields of the answer, and thm fails. *)

Require Img.Logic Img.Lib.
From Corelib Require Import PrimInt63.

Module Type SG.
  Parameter v : nat.
End SG.

Module G : SG.
  Parameter hidden : nat.
  Definition v : nat := 0.
End G.

Module Type S1.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 0.
End S1.

Module Type SG2.
  Parameter w : nat.
End SG2.

Module Type FT (X : S1).
  Parameter q : False.
End FT.

Module M1 : S1.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := 0.
  Definition u : h = 0 := eq_refl.
  Module E.
  End E.
  Module OnlyTypes.
    Module Type MT.
      Parameter z : False.
    End MT.
  End OnlyTypes.
  Module F (X : S1).
    Axiom fax : False.
  End F.
  Module F2 (X : S1) : SG2.
    Axiom fax2 : False.
    Definition w : nat := 0.
  End F2.
  Declare Module DF : FT.
End M1.

Module Type S5.
  Lemma c : {n : nat | n = 0 \/ (forall P Q : Prop, (P <-> Q) -> P = Q)}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End S5.

Module M5 : S5.
  Definition c : {n : nat | n = 0 \/ (forall P Q : Prop, (P <-> Q) -> P = Q)} :=
    exist _ 1 (or_intror Img.Logic.propositional_extensionality).
  Definition h : nat := 1.
  Definition u : h = 1 := eq_refl.
End M5.

Module U.
  Axiom unused_u : False.
  Definition w : nat := 0.
End U.

Module U2 <: S1.
  Axiom unused_u2 : False.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := 0.
  Definition u : h = 0 := eq_refl.
End U2.

Module Z : S1.
  Axiom z_ax : False.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := 0.
  Definition u : h = 0 := eq_refl.
End Z.

Module MP : S1.
  Primitive p := #int63_add.
  Symbol s : nat.
  Definition d := 1%uint63.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := 0.
  Definition u : h = 0 := eq_refl.
End MP.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : MP.h = 0) => real_proof) MP.u).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  intros n. reflexivity.
Qed.
