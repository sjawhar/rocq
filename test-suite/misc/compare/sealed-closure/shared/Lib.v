(* Sealed modules of a library root of the image. In each, the signature
   gives c an opaque body, h the transparent body proj1_sig c, and u : h = 1
   no body. The implementation's c is exist _ 1 (or_intror ax) for a library
   axiom ax, its h is 1 and its u is eq_refl, which names neither c nor ax.
   The kernel checked the signature's h against the implementation's h in
   the environment of the whole implementation, where c is the
   implementation's c, so u rests on ax through that check, and no term
   names the link. LP's axiom is propositional_extensionality, which the
   config permits; LC's is classic, which it does not. *)

Require Img.Logic.

Module Type SP.
  Lemma c : {n : nat | n = 0 \/ (forall P Q : Prop, (P <-> Q) -> P = Q)}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End SP.

Module LP : SP.
  Definition c : {n : nat | n = 0 \/ (forall P Q : Prop, (P <-> Q) -> P = Q)} :=
    exist _ 1 (or_intror Img.Logic.propositional_extensionality).
  Definition h : nat := 1.
  Definition u : h = 1 := eq_refl.
End LP.

Module Type SC.
  Lemma c : {n : nat | n = 0 \/ (forall P : Prop, P \/ ~ P)}.
  Proof. exists 0. left. reflexivity. Qed.
  Definition h : nat := proj1_sig c.
  Parameter u : h = 1.
End SC.

Module LC : SC.
  Definition c : {n : nat | n = 0 \/ (forall P : Prop, P \/ ~ P)} :=
    exist _ 1 (or_intror Img.Logic.classic).
  Definition h : nat := 1.
  Definition u : h = 1 := eq_refl.
End LC.

(* A sealed module of a library root whose implementation holds a primitive
   and a primitive literal, which no term uses: the config permits LPrim.p
   and the primitive type int. *)

From Corelib Require Import PrimInt63.

Module Type SLP.
  Parameter w : nat.
  Parameter e : w = 0.
End SLP.

Module LPrim : SLP.
  Primitive p := #int63_add.
  Definition d := 1%uint63.
  Definition w : nat := 0.
  Definition e : w = 0 := eq_refl.
End LPrim.
