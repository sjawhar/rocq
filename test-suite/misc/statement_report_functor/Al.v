(* Rows U4 (u4) to U9 (u9) and F37 (f37) to F46 (f46) of
   misc/statement_report_functor.sh, in the library T.Al: a module that a
   module alias or an identity functor makes another name for. U4 to U9
   read it at a submodule (U4, U5, U7, U9) or at a target that no
   implementation leads to (U6, U8); F37 and F38 at an application; F39
   and F40 inside the body of a sealed functor that an application reads,
   at a module of that body; F41 and F42 at a module of an application RG
   in a sealed scope, a functor's body (F41) or a sealed module (F42),
   whose type hides RG; F43 at a module of an application R2 in the body
   of an application R1, both outside the alias, where R1's type and R2's
   own type say different things of the module; F44 at a module of an
   application RG in a sealed module O44, whose type shows that module's
   field as a parameter where RG's own type defines it; F45 and F46 at
   such a module from an alias inside the sealed module, whose type shows
   RG (F45) or hides it (F46). The report reads each
   where the module it names declares it: U4 names A.Sub's axiom,
   T.Al.A.Sub.ax, and its unguarded fixpoint as the alias holds it,
   T.Al.C.Sub.loop, where Print Assumptions names both under C; U5, U9 and
   F39 to F42 are closed, as Print Assumptions says; F43 names the axiom
   of R2's body, T.Al.O43.R1.R2.A.ax, as Print Assumptions does; U7 names
   the unguarded fixpoint of A2.Sub's implementation, T.Al.A2.Sub.f, which
   the opaque proof of A2.Sub's type does not hold; U6 and U8 name the
   parameter of the declared module DM, T.Al.DM.Sub.x, where Print
   Assumptions names the sealed parameter of C6 and of E; F37 and F38 name
   the axiom of B's functor body, T.Al.B.a, where Print Assumptions names
   it under CB and EB; F44 and F45 name the unguarded fixpoint of RG's
   body, T.Al.O44.RG.A.g and T.Al.O45.RG.A.g, where Print Assumptions
   names it under C44 and under O45.C; F46 names it under the alias,
   T.Al.O46.C.g, where Print Assumptions names it under RG,
   T.Al.O46.RG.A.g. *)
Set Printing Fully Qualified.
Module Type S. Parameter x : nat. End S.
Module Type T. Declare Module Sub : S. End T.
Module A.
  Module Sub.
    Axiom ax : nat.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    Definition x := ax + (fun _ => 0) loop.
  End Sub.
End A.

(* U4: a submodule of a sealed alias *)
Module C : T := A.
Definition u4 := C.Sub.x.
Print Assumptions u4.

(* U5: a submodule of an alias in a sealed module's implementation *)
Module A5. Module Sub. Definition x := 0. End Sub. End A5.
Module Type OS. Parameter y : nat. End OS.
Module Outer : OS. Module C := A5. Definition y := C.Sub.x. End Outer.
Definition u5 := Outer.y.
Print Assumptions u5.

(* U6: an alias whose target is a submodule of a declared module *)
Declare Module DM : T.
Module C6 : S := DM.Sub.
Definition u6 := C6.x.
Print Assumptions u6.

(* U7: a sealed submodule of an unsealed alias, from an implementation
   body. The type of A2.Sub gives f an opaque proof, and the implementation
   is a fixpoint with its guard check bypassed: read through the alias in
   the implementation view, f names that fixpoint, which the public
   declaration of f, the opaque proof, does not reach. *)
Module Type S7.
  Lemma f : nat -> nat -> nat.
  Proof. exact (fun _ _ => O). Qed.
End S7.
Module A2.
  Module Sub : S7.
    #[bypass_check(guard)]
    Fixpoint f (n : nat) {struct n} : nat -> nat := fun x => S (f x x).
  End Sub.
End A2.
Module Ci := A2.
Module Sv : S. Definition x := (fun _ : nat -> nat -> nat => 0) Ci.Sub.f. End Sv.
Definition u7 := Sv.x.
Print Assumptions u7.

(* U8: an identity functor applied to a submodule of a declared module *)
Module Id (X : S) := X.
Module E : S := Id DM.Sub.
Definition u8 := E.x.
Print Assumptions u8.

(* F37: a sealed alias of an application; F38: a sealed identity
   application of it *)
Module Type ST. Parameter q : nat. End ST.
Module FTh (X : S) : ST. Axiom a : nat. Definition q := a. End FTh.
Module B := FTh A5.Sub.
Module CB : ST := B.
Definition f37 := CB.q.
Print Assumptions f37.
Module IdT (X : ST) := X.
Module EB : ST := IdT B.
Definition f38 := EB.q.
Print Assumptions f38.

(* U9: a submodule of an identity functor applied to a plain module *)
Module A9. Module Sub. Definition x := 0. End Sub. End A9.
Module Id9 (X : T) := X.
Module E9 : T := Id9 A9.
Definition u9 := E9.Sub.x.
Print Assumptions u9.

(* F39: an alias of a module of a sealed functor's body, which the
   functor's type does not declare *)
Module F39 (X : S) : ST. Module A. Definition x := 0. End A. Module C := A. Definition q := C.x. End F39.
Module R39 := F39 A5.Sub.
Definition f39 := R39.q.
Print Assumptions f39.

(* F40: an alias of a module of a sealed functor's body, which the
   functor's type declares with fewer fields *)
Module Type SM40. Declare Module Inner : ST. Parameter q2 : nat. End SM40.
Module F40 (X : S) : SM40.
  Module Inner. Definition q := 0. Definition r := 0. End Inner.
  Module CI := Inner.
  Definition q2 := CI.r.
End F40.
Module A40 := F40 A5.Sub.
Definition f40 := A40.q2.
Print Assumptions f40.

(* F41: an alias of a module of an application RG in a sealed functor's
   body, whose type hides RG *)
Module Type SG41. Declare Module A : S. End SG41.
Module G41 (Y : S) : SG41. Module A. Definition x := 0. End A. End G41.
Module F41 (X : S) : ST. Module RG := G41 X. Module C := RG.A. Definition q := C.x. End F41.
Module R41 := F41 A5.Sub.
Definition f41 := R41.q.
Print Assumptions f41.

(* F42: the same alias in a sealed module, whose type hides RG *)
Module O42 : OS. Module RG := G41 A5.Sub. Module C := RG.A. Definition y := C.x. End O42.
Definition f42 := O42.y.
Print Assumptions f42.

(* F43: an alias, in a sealed module, of a module of an application R2 in
   the body of an application R1. R1's type shows R2.A.x as a parameter,
   R2's own type as the manifest x := 0, and R2's body defines x from the
   axiom ax; the environment holds no R1, which O43's type hides, so C is
   read in R2's body, and C.x reaches ax. *)
Module Type SA043. Definition x : nat := 0. End SA043.
Module Type SAabs43. Parameter x : nat. End SAabs43.
Module Type SIG2m43. Declare Module A : SA043. End SIG2m43.
Module Type SIG2abs43. Declare Module A : SAabs43. End SIG2abs43.
Module Type SIG143. Declare Module R2 : SIG2abs43. End SIG143.
Module G243 (X : S) : SIG2m43.
  Module A. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End A.
End G243.
Module G143 (X : S) : SIG143. Module R2 := G243 X. End G143.
Module O43 : OS. Module R1 := G143 A5.Sub. Module C := R1.R2.A. Definition y := C.x. End O43.
Definition f43 := O43.y.
Print Assumptions f43.

(* F44: an alias of the module A of an application RG in a sealed module
   O44. O44's type shows A.x as a parameter; RG's own type, SG44, defines
   it as 0; RG's body defines it from a fixpoint whose guard check is
   bypassed. The environment holds RG.A as O44's type shows it, so C44.x
   leads to RG's body and its fixpoint. *)
Module Type SD44. Definition x : nat := 0. End SD44.
Module Type SG44. Declare Module A : SD44. End SG44.
Module Type SGp44. Declare Module A : S. End SGp44.
Module G44 (Y : S) : SG44.
  Module A.
    #[bypass_check(guard)]
    Fixpoint g (n : nat) : nat := match n with 0 => 0 | Datatypes.S m => g (Datatypes.S m) end.
    Definition x := g 0.
  End A.
End G44.
Module Type OS44. Declare Module RG : SGp44. End OS44.
Module O44 : OS44. Module RG := G44 A5.Sub. End O44.
Module C44 : S := O44.RG.A.
Definition f44 := C44.x.
Print Assumptions f44.

(* F45: an alias, in a sealed module O45, of the module A of an
   application RG in O45 itself. O45's type shows A.x as a parameter; RG's
   own type, SG44, defines it as 0; RG's body defines it from a fixpoint
   whose guard check is bypassed. The environment holds RG.A as O45's type
   shows it, so C.x leads to RG's body and its fixpoint, which RG's own
   type would hide. *)
Module Type OS45. Declare Module RG : SGp44. Parameter y : nat. End OS45.
Module O45 : OS45. Module RG := G44 A5.Sub. Module C : S := RG.A. Definition y := C.x. End O45.
Definition f45 := O45.y.
Print Assumptions f45.

(* F46: an alias, in a sealed module O46 whose type hides RG, of the
   module A of an application RG. RG's own type, SG44, defines A.x as 0;
   RG's body defines it from a fixpoint whose guard check is bypassed. The
   environment holds no RG.A, so C is read from RG's body, and C.x reaches
   its fixpoint, which RG's own type would hide. *)
Module O46 : OS. Module RG := G44 A5.Sub. Module C := RG.A. Definition y := C.x. End O46.
Definition f46 := O46.y.
Print Assumptions f46.
