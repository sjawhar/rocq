(* The application of a sealed functor whose implementation uses no axiom:
   FH (Z : EMPTY) : S1 holds the honest answer's implementation of M1 (c, h
   and u), MFH := FH Empty, and thm is a correct proof whose term names
   MFH.u. The checker cannot read the implementation of an application, so
   each declaration the closure reaches under MFH, MFH.u among them, is an
   axiom, and thm fails. *)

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

Module Type EMPTY.
End EMPTY.

Module Empty.
End Empty.

Module FH (Z : EMPTY) : S1.
  Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
  Definition h : nat := 0.
  Definition u : h = 0 := eq_refl.
End FH.

Module MFH := FH Empty.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : MFH.h = 0) => real_proof) MFH.u).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  intros n. reflexivity.
Qed.
