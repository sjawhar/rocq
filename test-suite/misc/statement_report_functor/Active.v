(* Row V12 of misc/statement_report_functor.sh, compiled with -noinit as
   T.Active, then forged by this directory's forge.ml (shape active): D's
   type keeps X's and Y's unsealed (kernel-linked) signatures and
   resolvers, but their expressions become X := P.K and Y := C.K. Because
   D.X and D.Y are linked aliases, the walks of C : H := D.X and
   P : H := D.Y read them on in Mod_impl.reached, through the declared
   fallback Mod_impl.declared_link_at, closing the mutual cycle in
   Mod_impl.resolve with a Stop. Each root alone, both orders and repeated
   roots stop and name the sealed parameters T.Active.P.x and T.Active.C.x.
   See ActiveSealed.v (row V13) for the unlinked variant that exercises
   alias_end's active-computation taint. *)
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
Module Type DT.
  Module X := X0.
  Module Y := Y0.
End DT.
Declare Module D : DT.
Module C : H := D.X.
Module P : H := D.Y.
