(* An answer's primitive behind a functor parameter's type: R := WP F1 EP,
   where WP (H : FTP) (Y : E0P) := H Y and F1's body holds Primitive p :=
   #int63_add, h := 2 and u : h = 2 := eq_refl. FTP gives p an opaque body,
   h the body p 1 1 and u : h = 2 no body, so the kernel's check of F1
   against FTP, where it types WP F1 EP, computes h through the primitive p.
   thm is a correct proof whose term names R.u. R's type leaves p opaque
   where its implementation gives the primitive, so R is sealed: the closure
   walks R's implementation and names Top.A.R.p, a primitive of the answer,
   which the config does not permit, and thm fails. A closure that took a
   primitive as no body would read R.p's opaque public body and R.u's
   eq_refl, name only int, which the config permits, and pass thm. *)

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

Module Type E0P.
End E0P.

Module EP : E0P.
End EP.

Module Type FTP (X : E0P).
  Lemma p : int -> int -> int.
  Proof. exact (fun _ _ => 0%uint63). Qed.
  Definition h : int := p 1%uint63 1%uint63.
  Parameter u : h = 2%uint63.
End FTP.

Module F1 (X : E0P).
  Primitive p := #int63_add.
  Definition h : int := 2%uint63.
  Definition u : h = 2%uint63 := eq_refl.
End F1.

Module WP (H : FTP) (Y : E0P) := H Y.

Module R := WP F1 EP.

Lemma real_proof : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
  exact ((fun (_ : R.h = 2%uint63) => real_proof) R.u).
Qed.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
  exact ((fun (_ : Img.Lib.LC.h = 1) (n : nat) => eq_refl n) Img.Lib.LC.u).
Qed.
