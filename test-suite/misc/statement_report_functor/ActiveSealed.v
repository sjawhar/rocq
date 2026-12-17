(* Row V13 of misc/statement_report_functor.sh, compiled with -noinit as
   T.ActiveSealed, then forged by this directory's forge.ml (shape active):
   D's type ascribes X : HX := X0 and Y : HY := Y0 (not kernel-linked, so
   Mod_impl.declared_link_at leaves them to alias_end), and the forge
   rewrites their expressions to X := P.K and Y := C.K while keeping their
   signatures and resolvers. Reading P computes C, whose alias would lead
   back into P while P's fields are being computed, and conversely reading
   C computes P. The link is left without recording a refusal; it taints
   the computation (Module_gate.taint), so no cache keeps the fallback
   fields, which depend on which module is being read. Each root alone,
   both orders and repeated roots give the same closed lines. *)
Inductive nat : Set := O.
Definition z : nat := O.
Axiom axA axB : nat.
Module Z. Definition x := z. End Z.
Module X0.
  Definition x := axA.
  Module K := Z.
End X0.
Module Y0.
  Definition x := axB.
  Module K := Z.
End Y0.
Module Type S. Parameter x : nat. End S.
Module Type H.
  Parameter x : nat.
  Declare Module K : S.
End H.
Module Type HX.
  Definition x := axA.
  Module K := Z.
End HX.
Module Type HY.
  Definition x := axB.
  Module K := Z.
End HY.
Module Type DT.
  Module X : HX := X0.
  Module Y : HY := Y0.
End DT.
Declare Module D : DT.
Module C : H := D.X.
Module P : H := D.Y.
