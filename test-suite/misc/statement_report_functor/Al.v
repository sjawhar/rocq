(* Rows U4 (u4) to U9 (u9), F37 (f37) to F52 (f52) and F376 (f376) of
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
   RG (F45) or hides it (F46); F47 at a module of a sealed module in the
   body of an unsealed functor that an application reads; F48 and F49
   from an alias in the body of an application, at a module of another
   application in that body; F51 at a module of an application whose own
   type defines the module's field. F50 reads a field that the environment
   defines in a module of an application, and F52 one it defines in the
   application itself. The report reads each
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
   names it under C44 and under O45.C; F46 is closed, where Print
   Assumptions names that fixpoint under RG, T.Al.O46.RG.A.g; F47 and F48
   name the unguarded fixpoint under the
   alias, T.Al.C47.g and T.Al.R48.C.g, as Print Assumptions does; F49, F50
   and F52 are closed, as Print Assumptions says; F51, and F376, which
   reads F51's alias as the argument of an application, are closed, where
   Print Assumptions names the axiom of the application's body. *)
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
   RG's body defines it from a fixpoint whose guard check is bypassed. y
   was typed against C's declaration in scope, its target RG.A as the
   application's type SG44 declares it, which gives x the body 0: the
   report is closed, where Print Assumptions reads RG's body and names its
   fixpoint. *)
Module O46 : OS. Module RG := G44 A5.Sub. Module C := RG.A. Definition y := C.x. End O46.
Definition f46 := O46.y.
Print Assumptions f46.

(* F47: an alias of the module M of a sealed module L in the body of the
   unsealed functor FU47 that P47 applies. L's type, TL47, defines M.x as
   0; M's implementation defines it from a fixpoint whose guard check is
   bypassed. The environment holds P47.L as FU47's body gives it, with M's
   implementation, so C47.x reaches the fixpoint. *)
Module Type TL47. Declare Module M : SD44. End TL47.
Module FU47 (X : S).
  Module L : TL47.
    Module M.
      #[bypass_check(guard)]
      Fixpoint g (n : nat) : nat := match n with 0 => 0 | Datatypes.S m => g (Datatypes.S m) end.
      Definition x := g 0.
    End M.
  End L.
End FU47.
Module P47 := FU47 A5.Sub.
Module C47 : S := P47.L.M.
Definition f47 := C47.x.
Print Assumptions f47.

(* F48: an alias, in the body of the sealed functor F48, of the module A of
   the application RG in that body. F48's type, SF48, shows RG with RG's own
   type, SG44, which defines A.x as 0; RG's body defines it from a fixpoint
   whose guard check is bypassed. The alias lies inside the body of the
   application R48, so its source is read in that body, as Print
   Assumptions reads it. *)
Module Type SF48. Declare Module RG : SG44. Parameter y : nat. End SF48.
Module F48 (X : S) : SF48. Module RG := G44 X. Module C : S := RG.A. Definition y := C.x. End F48.
Module R48 := F48 A5.Sub.
Definition f48 := R48.y.
Print Assumptions f48.

(* F49: an alias, in the body of the sealed functor F49, of the module A of
   the application RG in that body. F49's type shows RG with A.x alone
   (SGp44); RG's own type, SGz49, gives A both x and z, and RG's body
   defines z as 0. The alias reads RG's body, where C.z is 0. *)
Module Type SAz49. Parameter x : nat. Parameter z : nat. End SAz49.
Module Type SGz49. Declare Module A : SAz49. End SGz49.
Module G49 (Y : S) : SGz49. Module A. Definition x := 0. Definition z := 0. End A. End G49.
Module Type SF49. Declare Module RG : SGp44. Parameter y : nat. End SF49.
Module F49 (X : S) : SF49. Module RG := G49 X. Module C := RG.A. Definition y := C.z. End F49.
Module R49 := F49 A5.Sub.
Definition f49 := R49.y.
Print Assumptions f49.

(* F50: the field x of the module A of the application RG50, which the
   environment defines as 0 (RG50's type, SG44), read from the
   implementation of the sealed module O50; RG50's body defines it from a
   fixpoint whose guard check is bypassed. The closure takes the
   environment's definition, as Print Assumptions does. *)
Module RG50 := G44 A5.Sub.
Module O50 : OS. Definition y := RG50.A.x. End O50.
Definition f50 := O50.y.
Print Assumptions f50.

(* F51: a sealed alias, under no application, of the module A of the
   application RG51, whose own type, SIG2m43, defines A.x as 0 while its
   body defines it from the axiom ax. The environment holds RG51.A with
   that definition, so the report reads it and is closed, as the reading
   that does not enter functor applications is; Print Assumptions reads
   the body and names ax. *)
Module RG51 := G243 A5.Sub.
Module C51 : S := RG51.A.
Definition f51 := C51.x.
Print Assumptions f51.

(* F52: the field x of the application RG52, which the environment defines
   as 0 (RG52's type, SD44), read from the implementation of the sealed
   module O52; RG52's body defines it from a fixpoint whose guard check is
   bypassed. The field's module is the application itself, under no other
   application. The closure takes the environment's definition, as Print
   Assumptions does. *)
Module G52 (Y : S) : SD44.
  #[bypass_check(guard)]
  Fixpoint g (n : nat) : nat := match n with 0 => 0 | Datatypes.S m => g (Datatypes.S m) end.
  Definition x := g 0.
End G52.
Module RG52 := G52 A5.Sub.
Module O52 : OS. Definition y := RG52.x. End O52.
Definition f52 := O52.y.
Print Assumptions f52.

(* F376: F51's alias C51 as the argument of the application R376 of FA376,
   whose body reads it through the parameter X. The report reads C51's own
   declaration, which gives x no body, and C51's implementation, which F51
   reads: the environment's RG51.A, whose x is 0. So it is closed, as on
   F51, where Print Assumptions names the axiom of RG51's body under C51,
   T.Al.C51.ax (pinned). *)
Module FA376 (X : S). Definition p := X.x. End FA376.
Module R376 := FA376 C51.
Definition f376 := R376.p.
Print Assumptions f376.
