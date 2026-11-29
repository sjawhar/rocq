(* An honest library. M is sealed with the module type S, whose nested module
   type T holds a submodule N (with y := true), a field y := false, an axiom
   q : eq bool y y, and a deeper nested module type U with a submodule P (with
   w := true), a field w := false and an axiom s : eq bool w w. N.y and y, and
   P.w and w, are distinct. *)

Unset Elimination Schemes.

Inductive bool : Set := true | false.

Inductive eq (A : Type) (x : A) : forall _ : A, Prop := eq_refl : eq A x x.

Module Type S.
  Module Type T.
    Module N.
      Definition y : bool := true.
    End N.
    Definition y : bool := false.
    Parameter q : eq bool y y.
    Module Type U.
      Module P.
        Definition w : bool := true.
      End P.
      Definition w : bool := false.
      Parameter s : eq bool w w.
    End U.
  End T.
End S.

Module M : S.
  Module Type T.
    Module N.
      Definition y : bool := true.
    End N.
    Definition y : bool := false.
    Parameter q : eq bool y y.
    Module Type U.
      Module P.
        Definition w : bool := true.
      End P.
      Definition w : bool := false.
      Parameter s : eq bool w w.
    End U.
  End T.
End M.
