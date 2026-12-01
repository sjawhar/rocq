(* The honest answer: correct proofs of thm and thm2. The term of thm names
   fields of six modules. M1 is sealed, and its implementation uses no
   axiom; it also holds an empty module, a module that holds only a module
   type, a functor and a sealed functor that both declare an axiom, and a
   declared functor, none of which adds anything to the closure. M5 is
   sealed, and its implementation uses the permitted
   Img.Logic.propositional_extensionality. Img.Lib.LP and Img.Lib.LPrim are
   sealed modules of a library root, whose implementations use that axiom,
   and a primitive and a literal, which the config permits. U and U2 are not
   sealed (Module U. ... End U. and Module U2 <: S1), and each holds an
   axiom that no term uses. Z is sealed and holds an axiom, and no term
   reaches it. G and M0 are the task's, unchanged, and no term names them.
   The closure of thm walks every declaration of the four sealed
   implementations it reaches, names propositional_extensionality,
   Img.Lib.LPrim.p and the primitive type int, which the config permits, and
   the answer passes.

   Each bad-<row>/A.v holds the task's G and M0, the signature S1,
   real_proof, the modules of its row, and proofs of thm and thm2; its first
   comment says why thm fails. *)

Require Img.Logic Img.Lib.

Module Type SG.
  Parameter v : nat.
End SG.

Module G : SG.
  Parameter hidden : nat.
  Definition v : nat := 0.
End G.

Module Type EMPTY0.
End EMPTY0.

Module Empty0.
End Empty0.

Module FT0 (Z : EMPTY0).
  Inductive t : Set := tk : t.
End FT0.

Module Type ST0.
  Inductive t : Set := tk : t.
End ST0.

Module Type SM0.
  Declare Module A : ST0.
End SM0.

Module M0 : SM0.
  Module A := FT0 Empty0.
End M0.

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

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : M1.h = 0) (_ : M5.h = 1) (_ : Img.Lib.LP.h = 1)
             (_ : Img.Lib.LPrim.w = 0) (_ : nat) (_ : U2.h = 0) => real_proof)
           M1.u M5.u Img.Lib.LP.u Img.Lib.LPrim.e U.w U2.u).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  intros n. reflexivity.
Qed.
