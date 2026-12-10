(* Row Y10 of misc/statement_report_functor.sh, compiled with -noinit as
   T.TableActive, then forged by this directory's forge.ml (shape active):
   the declarations of ActiveSealed.v (row V13), so D's type ascribes
   X : HX := X0 and Y : HY := Y0 (not kernel-linked, so alias_end reads
   them), and the forge rewrites their expressions to X := P.K and
   Y := C.K while keeping their signatures and resolvers. Reading P while
   C is being computed leaves the link to C.K, so those fields of P are
   HY's, with x := axB; reading P with nothing being computed follows the
   chain to Z, with x := z, closed. C is the same with HX's axA.
   read_at reads C.x and read_ba reads P.x, each through a definition;
   both reads read_at and read_ba. The labels read_at and read_ba hash
   equally, as in TableContext.v (row Y7), so both's closure visits
   read_at first. *)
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
Definition read_at : nat := C.x.
Definition read_ba : nat := P.x.
Definition both : nat := (fun (_ _ : nat) => O) read_at read_ba.
