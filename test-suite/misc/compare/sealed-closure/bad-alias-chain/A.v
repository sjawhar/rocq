(* bad-functor-declared-unused at the end of two chains of 40 aliases: G1 :=
   M.F and Gk := G(k-1), with N := G40 E, and B1 := N and Bk := B(k-1). thm
   is a correct proof whose term names N.p and B40.p. Each alias reads the
   walks of the one before it once, so the chains cost the closure a time
   linear in their length; a closure that read them twice at each step would
   build lists of more than 2^39 entries and give no verdict. N's head G40
   names M.F, which lies in M, so the closure walks M's implementation,
   names M.unused, and thm fails. *)

Require Img.Logic Img.Lib.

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

Module Type E0.
End E0.

Module E : E0.
End E.

Module Type U.
  Lemma c : {n : nat | n = 0 \/ False}.
  Proof. exists 0. left. reflexivity. Qed.
  Parameter p : True.
End U.

Module Type SD.
  Declare Module F (X : E0) : U.
End SD.

Module M : SD.
  Axiom unused : False.
  Module F (X : E0).
    Definition c : {n : nat | n = 0 \/ False} := exist _ 0 (or_introl eq_refl).
    Definition p : True := match c with exist _ _ _ => I end.
  End F.
End M.

Module G1 := M.F.
Module G2 := G1.
Module G3 := G2.
Module G4 := G3.
Module G5 := G4.
Module G6 := G5.
Module G7 := G6.
Module G8 := G7.
Module G9 := G8.
Module G10 := G9.
Module G11 := G10.
Module G12 := G11.
Module G13 := G12.
Module G14 := G13.
Module G15 := G14.
Module G16 := G15.
Module G17 := G16.
Module G18 := G17.
Module G19 := G18.
Module G20 := G19.
Module G21 := G20.
Module G22 := G21.
Module G23 := G22.
Module G24 := G23.
Module G25 := G24.
Module G26 := G25.
Module G27 := G26.
Module G28 := G27.
Module G29 := G28.
Module G30 := G29.
Module G31 := G30.
Module G32 := G31.
Module G33 := G32.
Module G34 := G33.
Module G35 := G34.
Module G36 := G35.
Module G37 := G36.
Module G38 := G37.
Module G39 := G38.
Module G40 := G39.

Module N := G40 E.

Module B1 := N.
Module B2 := B1.
Module B3 := B2.
Module B4 := B3.
Module B5 := B4.
Module B6 := B5.
Module B7 := B6.
Module B8 := B7.
Module B9 := B8.
Module B10 := B9.
Module B11 := B10.
Module B12 := B11.
Module B13 := B12.
Module B14 := B13.
Module B15 := B14.
Module B16 := B15.
Module B17 := B16.
Module B18 := B17.
Module B19 := B18.
Module B20 := B19.
Module B21 := B20.
Module B22 := B21.
Module B23 := B22.
Module B24 := B23.
Module B25 := B24.
Module B26 := B25.
Module B27 := B26.
Module B28 := B27.
Module B29 := B28.
Module B30 := B29.
Module B31 := B30.
Module B32 := B31.
Module B33 := B32.
Module B34 := B33.
Module B35 := B34.
Module B36 := B35.
Module B37 := B36.
Module B38 := B37.
Module B39 := B38.
Module B40 := B39.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ _ : True) => real_proof) N.p B40.p).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  exact ((fun (_ : Img.Lib.LC.h = 1) (n : nat) => eq_refl n) Img.Lib.LC.u).
Qed.
